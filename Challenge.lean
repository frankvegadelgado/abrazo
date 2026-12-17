module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Abrazo

structure Clause3 (V : Type) where
  x : V
  y : V
  z : V
  positive : Bool

abbrev Literal (V : Type) := V × Bool

inductive Clause2 (V : Type)
  | unit (a : Literal V)
  | binary (a b : Literal V)

def literalValue {V : Type} (a : V → Bool) (l : Literal V) : Bool :=
  if l.2 then a l.1 else !(a l.1)

def Clause3.eval {V : Type} (c : Clause3 V) (a : V → Bool) : Bool :=
  literalValue a (c.x, c.positive) || literalValue a (c.y, c.positive) ||
    literalValue a (c.z, c.positive)

def Clause2.eval {V : Type} (a : V → Bool) : Clause2 V → Bool
  | .unit l => literalValue a l
  | .binary l r => literalValue a l || literalValue a r

def Clause2.horn {V : Type} : Clause2 V → Bool
  | .unit _ => true
  | .binary l r => !(l.2 && r.2)

def Clause2.monotone {V : Type} : Clause2 V → Bool
  | .unit _ => true
  | .binary l r => l.2 == r.2

/-- The ten clauses, with opposite polarity in the negative branch. -/
def rawBlock {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    List (Clause2 (V ⊕ Fin m)) :=
  let p := c.positive
  let x := Sum.inl c.x
  let y := Sum.inl c.y
  let z := Sum.inl c.z
  let w := Sum.inr i
  [.unit (x, p), .unit (y, p), .unit (z, p), .unit (w, !p),
   .binary (x, !p) (y, !p), .binary (y, !p) (z, !p), .binary (x, !p) (z, !p),
   .binary (x, p) (w, p), .binary (y, p) (w, p), .binary (z, p) (w, p)]

/-- Three private selectors, with one implication per source literal. -/
def hornBlock {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    List (Clause2 (V ⊕ (Fin m × Fin 3))) :=
  let u := Sum.inr (i, (0 : Fin 3))
  let v := Sum.inr (i, (1 : Fin 3))
  let w := Sum.inr (i, (2 : Fin 3))
  [.unit (u, true), .unit (v, true), .unit (w, true),
   .binary (u, false) (v, false), .binary (v, false) (w, false),
   .binary (u, false) (w, false),
   .binary (u, false) (Sum.inl c.x, c.positive),
   .binary (v, false) (Sum.inl c.y, c.positive),
   .binary (w, false) (Sum.inl c.z, c.positive)]

def blockScore {V : Type} (a : V → Bool) (block : List (Clause2 V)) : ℕ :=
  (block.map fun c => (c.eval a).toNat).sum

def sourceScore {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (a : V → Bool) : ℕ :=
  ∑ i, ((F i).eval a).toNat

def targetScore {V : Type} {m : ℕ} (F : Fin m → List (Clause2 V)) (a : V → Bool) : ℕ :=
  ∑ i, blockScore a (F i)

def HasOptimum {V S : Type} [LE S] (score : (V → Bool) → S) (k : S) : Prop :=
  (∃ a, score a = k) ∧ ∀ a, score a ≤ k

/-- Ten clause occurrences, each of weight one half of the source weight. -/
def weightedBlock {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    List (Clause2 (V ⊕ (Fin m × Fin 2))) :=
  let p := c.positive
  let x := Sum.inl c.x
  let y := Sum.inl c.y
  let z := Sum.inl c.z
  let a := Sum.inr (i, (0 : Fin 2))
  let b := Sum.inr (i, (1 : Fin 2))
  [.binary (x, p) (y, p), .binary (x, !p) (y, !p),
   .binary (x, p) (b, p), .binary (x, !p) (b, !p),
   .binary (y, p) (b, p), .binary (y, !p) (b, !p),
   .binary (z, p) (a, p), .binary (z, p) (a, p),
   .binary (a, !p) (b, !p), .binary (a, !p) (b, !p)]

/-- The seven distinct clauses of the unrestricted weighted gadget. -/
def generalBlock {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    List (Clause2 (V ⊕ Fin m)) :=
  let p := c.positive
  let x := Sum.inl c.x
  let y := Sum.inl c.y
  let z := Sum.inl c.z
  let b := Sum.inr i
  [.binary (x, p) (y, p), .binary (x, !p) (y, !p),
   .binary (x, p) (b, p), .binary (x, !p) (b, !p),
   .binary (y, p) (b, p), .binary (y, !p) (b, !p),
   .binary (z, p) (b, !p), .binary (z, p) (b, !p)]

def weightedSourceScore {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (W : Fin m → ℚ)
    (a : V → Bool) : ℚ :=
  ∑ i, W i * ((F i).eval a).toNat

def weightedBlocksScore {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V)) (W : Fin m → ℚ)
    (a : V → Bool) : ℚ :=
  ∑ i, (W i / 2) * blockScore a (G i)

def weightedTargetScore {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (W : Fin m → ℚ)
    (a : V ⊕ (Fin m × Fin 2) → Bool) : ℚ :=
  weightedBlocksScore (fun i => weightedBlock (F i) i) W a

def generalTargetScore {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (W : Fin m → ℚ)
    (a : V ⊕ Fin m → Bool) : ℚ :=
  weightedBlocksScore (fun i => generalBlock (F i) i) W a

structure NAEClause (V : Type) where
  first : Literal V
  second : Literal V
  third : Literal V

def NAEClause.eval {V : Type} (a : V → Bool) (c : NAEClause V) : Bool :=
  let x := literalValue a c.first
  let y := literalValue a c.second
  let z := literalValue a c.third
  (x || y || z) && (!x || !y || !z)

/-- The single shared anchor is the variable none. -/
def Clause2.sharedNAE {V : Type} : Clause2 V → NAEClause (Option V)
  | .unit (v, p) => ⟨(none, true), (some v, p), (some v, p)⟩
  | .binary (u, p) (v, q) => ⟨(none, true), (some u, p), (some v, q)⟩

def decodeSharedNAE {V : Type} (a : Option V → Bool) : V → Bool :=
  fun v => if a none then !(a (some v)) else a (some v)

def weightedClause2Score {V : Type} (F : List (Clause2 V × ℚ)) (a : V → Bool) : ℚ :=
  (F.map fun (c, w) => w * (c.eval a).toNat).sum

def weightedNAEScore {V : Type} (F : List (NAEClause V × ℚ)) (a : V → Bool) : ℚ :=
  (F.map fun (c, w) => w * (c.eval a).toNat).sum

def sharedNAEBlocksScore {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V)) (W : Fin m → ℚ)
    (a : Option V → Bool) : ℚ :=
  ∑ i, weightedNAEScore ((G i).map fun c => (c.sharedNAE, W i / 2)) a

def negateLiteral {V : Type} (l : Literal V) : Literal V :=
  (l.1, !l.2)

def NAEClause.cyclic {V : Type} (c : NAEClause V) : List (Clause2 V) :=
  [.binary (negateLiteral c.first) c.second,
   .binary (negateLiteral c.second) c.third,
   .binary (negateLiteral c.third) c.first]

def naeTotalWeight {V : Type} (F : List (NAEClause V × ℚ)) : ℚ :=
  (F.map Prod.snd).sum

def cyclicMinScore {V : Type} (F : List (NAEClause V × ℚ)) (a : V → Bool) : ℚ :=
  weightedClause2Score (F.flatMap fun (c, w) => c.cyclic.map fun d => (d, w)) a

def sharedNAEBlockWeight {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V))
    (W : Fin m → ℚ) : ℚ :=
  ∑ i, naeTotalWeight ((G i).map fun c => (c.sharedNAE, W i / 2))

def cyclicMinBlocksScore {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V))
    (W : Fin m → ℚ) (a : Option V → Bool) : ℚ :=
  ∑ i, cyclicMinScore ((G i).map fun c => (c.sharedNAE, W i / 2)) a

def HasMinimum {V : Type} (score : (V → Bool) → ℚ) (k : ℚ) : Prop :=
  (∃ a, score a = k) ∧ ∀ a, k ≤ score a

theorem raw_monotone {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    (rawBlock c i).all Clause2.monotone = true := by
  sorry

theorem raw_not_horn {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    (rawBlock c i).all Clause2.horn = false := by
  sorry

theorem raw_optimum {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (k : ℕ)
    (h : HasOptimum (sourceScore F) k) :
    (∀ i, (rawBlock (F i) i).all Clause2.monotone = true) ∧
      HasOptimum (targetScore fun i => rawBlock (F i) i) (6 * m + k) := by
  sorry

theorem thm_main {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    HasOptimum (generalTargetScore F W) ((5 / 2) * (∑ i, W i) + k) := by
  sorry

theorem monotone_optimum {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    (∀ i, (weightedBlock (F i) i).all Clause2.monotone = true) ∧
      HasOptimum (weightedTargetScore F W) ((7 / 2) * (∑ i, W i) + k) := by
  sorry

theorem horn_optimum {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (k : ℕ)
    (h : HasOptimum (sourceScore F) k) :
    (∀ i, (hornBlock (F i) i).all Clause2.horn = true) ∧
      HasOptimum (targetScore fun i => hornBlock (F i) i) (6 * m + k) := by
  sorry

theorem monotone_gap_separation (ρ : ℚ) (hρ : 35 / 36 < ρ) :
    ∃ ε : ℚ, 0 < ε ∧ 7 / 2 + (7 / 8 + ε) < (9 / 2) * ρ := by
  sorry

theorem gap_separation (ρ : ℚ) (hρ : 27 / 28 < ρ) :
    ∃ ε : ℚ, 0 < ε ∧ 5 / 2 + (7 / 8 + ε) < (7 / 2) * ρ := by
  sorry

theorem shared_nae_clause {V : Type} (c : Clause2 V) (a : Option V → Bool) :
    c.sharedNAE.eval a = c.eval (decodeSharedNAE a) := by
  sorry

theorem shared_nae_weighted_score {V : Type} (F : List (Clause2 V × ℚ))
    (a : Option V → Bool) :
    weightedNAEScore (F.map fun (c, w) => (c.sharedNAE, w)) a =
      weightedClause2Score F (decodeSharedNAE a) := by
  sorry

theorem shared_nae_optimum {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V))
    (W : Fin m → ℚ) (k : ℚ) :
    HasOptimum (sharedNAEBlocksScore G W) k ↔ HasOptimum (weightedBlocksScore G W) k := by
  sorry

theorem shared_nae_from_three {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    HasOptimum (sharedNAEBlocksScore (fun i => generalBlock (F i) i) W)
        ((5 / 2) * (∑ i, W i) + k) ∧
      HasOptimum (sharedNAEBlocksScore (fun i => weightedBlock (F i) i) W)
        ((7 / 2) * (∑ i, W i) + k) := by
  sorry

theorem cyclic_min_score {V : Type} (F : List (NAEClause V × ℚ)) (a : V → Bool) :
    cyclicMinScore F a = 3 * naeTotalWeight F - weightedNAEScore F a := by
  sorry

theorem cyclic_min_from_three {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    HasMinimum (cyclicMinBlocksScore (fun i => generalBlock (F i) i) W)
        ((19 / 2) * (∑ i, W i) - k) ∧
      HasMinimum (cyclicMinBlocksScore (fun i => weightedBlock (F i) i) W)
        ((23 / 2) * (∑ i, W i) - k) := by
  sorry

theorem cyclic_min_ratio (Q k s ρ : ℚ) (hk : k ≤ Q) (hρ : ρ ≤ 1) (hs : ρ * k ≤ s) :
    3 * Q - s ≤ (1 + (1 - ρ) / 2) * (3 * Q - k) := by
  sorry

theorem cyclic_nae_ratio (Q k s α : ℚ) (hk : 3 * Q / 4 ≤ k)
    (hα : 1 ≤ α) (hs : 3 * Q - s ≤ α * (3 * Q - k)) :
    (4 - 3 * α) * k ≤ s := by
  sorry

theorem cyclic_min_gap (α : ℚ) (hα : α < 69 / 68) :
    ∃ ε : ℚ, 0 < ε ∧ α * (17 / 2) < 69 / 8 - ε := by
  sorry

theorem cyclic_monotone_min_gap (α : ℚ) (hα : α < 85 / 84) :
    ∃ ε : ℚ, 0 < ε ∧ α * (21 / 2) < 85 / 8 - ε := by
  sorry

end Abrazo
