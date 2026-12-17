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

def weightedExtension {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (f : V → Bool) :
    V ⊕ (Fin m × Fin 2) → Bool :=
  Sum.elim f fun (i, j) =>
    let c := F i
    let b := !(literalValue f (c.x, c.positive) || literalValue f (c.y, c.positive)) &&
      literalValue f (c.z, c.positive)
    let value := if j = 0 then !b else b
    if c.positive then value else !value

def generalExtension {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (f : V → Bool) :
    V ⊕ Fin m → Bool :=
  Sum.elim f fun i =>
    let c := F i
    let b := !(literalValue f (c.x, c.positive) || literalValue f (c.y, c.positive)) &&
      literalValue f (c.z, c.positive)
    if c.positive then b else !b

theorem weighted_block_monotone {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    (weightedBlock c i).all Clause2.monotone = true := by
  cases hp : c.positive <;> simp [weightedBlock, Clause2.monotone, hp]

theorem weighted_block_upper {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m)
    (f : V ⊕ (Fin m × Fin 2) → Bool) :
    blockScore f (weightedBlock c i) ≤ 7 + 2 * (c.eval (f ∘ Sum.inl)).toNat := by
  cases hp : c.positive <;> cases hx : f (Sum.inl c.x) <;> cases hy : f (Sum.inl c.y) <;>
    cases hz : f (Sum.inl c.z) <;> cases ha : f (Sum.inr (i, 0)) <;>
    cases hb : f (Sum.inr (i, 1)) <;>
    simp [weightedBlock, blockScore, Clause2.eval, Clause3.eval, literalValue, Function.comp,
      hp, hx, hy, hz, ha, hb]

theorem weighted_block_attain {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (i : Fin m) (f : V → Bool) :
    blockScore (weightedExtension F f) (weightedBlock (F i) i) =
      7 + 2 * ((F i).eval f).toNat := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases hp : (F i).positive <;> cases hx : f (F i).x <;> cases hy : f (F i).y <;>
    cases hz : f (F i).z <;>
    simp [weightedExtension, weightedBlock, blockScore, Clause2.eval, Clause3.eval, literalValue,
      hp, hx, hy, hz, h10]

theorem general_block_upper {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m)
    (f : V ⊕ Fin m → Bool) :
    blockScore f (generalBlock c i) ≤ 5 + 2 * (c.eval (f ∘ Sum.inl)).toNat := by
  cases hp : c.positive <;> cases hx : f (Sum.inl c.x) <;> cases hy : f (Sum.inl c.y) <;>
    cases hz : f (Sum.inl c.z) <;> cases hb : f (Sum.inr i) <;>
    simp [generalBlock, blockScore, Clause2.eval, Clause3.eval, literalValue, Function.comp,
      hp, hx, hy, hz, hb]

theorem general_block_attain {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (i : Fin m) (f : V → Bool) :
    blockScore (generalExtension F f) (generalBlock (F i) i) =
      5 + 2 * ((F i).eval f).toNat := by
  cases hp : (F i).positive <;> cases hx : f (F i).x <;> cases hy : f (F i).y <;>
    cases hz : f (F i).z <;>
    simp [generalExtension, generalBlock, blockScore, Clause2.eval, Clause3.eval, literalValue,
      hp, hx, hy, hz]

private theorem weighted_optimum_of_blocks {V A : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (G : Fin m → List (Clause2 A)) (B : ℕ)
    (restrict : (A → Bool) → V → Bool) (extend : (V → Bool) → A → Bool)
    (upper : ∀ a i, blockScore a (G i) ≤ B + 2 * ((F i).eval (restrict a)).toNat)
    (attain : ∀ a i, blockScore (extend a) (G i) = B + 2 * ((F i).eval a).toNat)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    HasOptimum (weightedBlocksScore G W) (((B : ℚ) / 2) * (∑ i, W i) + k) := by
  have hsum (f : V → Bool) :
      (∑ i : Fin m, (((B : ℚ) / 2) * W i + W i * ((F i).eval f).toNat)) =
        ((B : ℚ) / 2) * (∑ i, W i) + weightedSourceScore F W f := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    rfl
  obtain ⟨⟨f, hf⟩, hmax⟩ := h
  refine ⟨⟨extend f, ?_⟩, ?_⟩
  · unfold weightedBlocksScore
    rw [← hf, ← hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [attain, Nat.cast_add, Nat.cast_mul]
    push_cast
    ring
  · intro a
    calc
      weightedBlocksScore G W a ≤
          ∑ i : Fin m, (((B : ℚ) / 2) * W i + W i * ((F i).eval (restrict a)).toNat) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : (blockScore a (G i) : ℚ) ≤
            (B : ℚ) + 2 * (((F i).eval (restrict a)).toNat : ℚ) := by
          exact_mod_cast upper a i
        calc
          W i / 2 * (blockScore a (G i) : ℚ) ≤
              W i / 2 * ((B : ℚ) + 2 * (((F i).eval (restrict a)).toNat : ℚ)) :=
            mul_le_mul_of_nonneg_left hi (by linarith [hW i])
          _ = ((B : ℚ) / 2) * W i + W i * ((F i).eval (restrict a)).toNat := by ring
      _ = ((B : ℚ) / 2) * (∑ i, W i) + weightedSourceScore F W (restrict a) := hsum _
      _ ≤ ((B : ℚ) / 2) * (∑ i, W i) + k := by
        have hrestrict : weightedSourceScore F W (restrict a) ≤ k := hmax (restrict a)
        exact add_le_add (le_refl _) hrestrict

theorem weighted_optimum_proof {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    (∀ i, (weightedBlock (F i) i).all Clause2.monotone = true) ∧
      HasOptimum (weightedTargetScore F W) ((7 / 2) * (∑ i, W i) + k) :=
  ⟨fun i => weighted_block_monotone (F i) i,
    weighted_optimum_of_blocks F _ 7 (fun a => a ∘ Sum.inl) (weightedExtension F)
      (fun a i => weighted_block_upper (F i) i a) (fun a i => weighted_block_attain F i a)
      W hW k h⟩

theorem general_optimum_proof {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    HasOptimum (generalTargetScore F W) ((5 / 2) * (∑ i, W i) + k) :=
  weighted_optimum_of_blocks F _ 5 (fun a => a ∘ Sum.inl) (generalExtension F)
    (fun a i => general_block_upper (F i) i a) (fun a i => general_block_attain F i a)
    W hW k h

def rawExtension {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (a : V → Bool) :
    V ⊕ Fin m → Bool :=
  Sum.elim a fun i =>
    let c := F i
    if literalValue a (c.x, c.positive) && literalValue a (c.y, c.positive) &&
        literalValue a (c.z, c.positive) then !c.positive else c.positive

def hornExtension {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (a : V → Bool) :
    V ⊕ (Fin m × Fin 3) → Bool :=
  Sum.elim a fun (i, j) =>
    let c := F i
    let x := literalValue a (c.x, c.positive)
    let y := literalValue a (c.y, c.positive)
    let z := literalValue a (c.z, c.positive)
    if j = 0 then x else if j = 1 then !x && y else !x && !y && z

theorem raw_block_upper {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m)
    (a : V ⊕ Fin m → Bool) :
    blockScore a (rawBlock c i) ≤ 6 + (c.eval (a ∘ Sum.inl)).toNat := by
  cases hp : c.positive <;> cases hx : a (Sum.inl c.x) <;> cases hy : a (Sum.inl c.y) <;>
    cases hz : a (Sum.inl c.z) <;> cases hw : a (Sum.inr i) <;>
    simp [rawBlock, blockScore, Clause2.eval, Clause3.eval, literalValue, Function.comp,
      hp, hx, hy, hz, hw]

theorem raw_block_attain {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (i : Fin m) (a : V → Bool) :
    blockScore (rawExtension F a) (rawBlock (F i) i) = 6 + ((F i).eval a).toNat := by
  cases hp : (F i).positive <;> cases hx : a (F i).x <;> cases hy : a (F i).y <;>
    cases hz : a (F i).z <;>
    simp [rawExtension, rawBlock, blockScore, Clause2.eval, Clause3.eval, literalValue,
      hp, hx, hy, hz]

theorem horn_block_upper {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m)
    (a : V ⊕ (Fin m × Fin 3) → Bool) :
    blockScore a (hornBlock c i) ≤ 6 + (c.eval (a ∘ Sum.inl)).toNat := by
  cases hp : c.positive <;> cases hx : a (Sum.inl c.x) <;> cases hy : a (Sum.inl c.y) <;>
    cases hz : a (Sum.inl c.z) <;> cases hu : a (Sum.inr (i, 0)) <;>
    cases hv : a (Sum.inr (i, 1)) <;> cases hw : a (Sum.inr (i, 2)) <;>
    simp [hornBlock, blockScore, Clause2.eval, Clause3.eval, literalValue, Function.comp,
      hp, hx, hy, hz, hu, hv, hw]

theorem horn_block_attain {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (i : Fin m) (a : V → Bool) :
    blockScore (hornExtension F a) (hornBlock (F i) i) = 6 + ((F i).eval a).toNat := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases hp : (F i).positive <;> cases hx : a (F i).x <;> cases hy : a (F i).y <;>
    cases hz : a (F i).z <;>
    simp [hornExtension, hornBlock, blockScore, Clause2.eval, Clause3.eval, literalValue,
      hp, hx, hy, hz, h10, h20, h21]

theorem horn_block_valid {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    (hornBlock c i).all Clause2.horn = true := by
  simp [hornBlock, Clause2.horn]

theorem raw_block_not_horn {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    (rawBlock c i).all Clause2.horn = false := by
  cases h : c.positive <;> simp [rawBlock, Clause2.horn, h]

theorem raw_block_monotone {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    (rawBlock c i).all Clause2.monotone = true := by
  cases h : c.positive <;> simp [rawBlock, Clause2.monotone, h]

private theorem optimum_of_blocks {V A : Type} {m : ℕ}
    (F : Fin m → Clause3 V) (G : Fin m → List (Clause2 A))
    (restrict : (A → Bool) → V → Bool) (extend : (V → Bool) → A → Bool)
    (upper : ∀ a i, blockScore a (G i) ≤ 6 + ((F i).eval (restrict a)).toNat)
    (attain : ∀ a i, blockScore (extend a) (G i) = 6 + ((F i).eval a).toNat)
    (k : ℕ) (h : HasOptimum (sourceScore F) k) :
    HasOptimum (targetScore G) (6 * m + k) := by
  have hsum (a : V → Bool) : (∑ i : Fin m, (6 + ((F i).eval a).toNat)) =
      6 * m + sourceScore F a := by
    rw [Finset.sum_add_distrib]
    simp [sourceScore, Nat.mul_comm]
  obtain ⟨⟨a, ha⟩, hmax⟩ := h
  constructor
  · use extend a
    simp only [targetScore, attain]
    rw [hsum, ha]
  · intro b
    calc
      targetScore G b ≤ ∑ i : Fin m, (6 + ((F i).eval (restrict b)).toNat) :=
        Finset.sum_le_sum fun i _ => upper b i
      _ = 6 * m + sourceScore F (restrict b) := hsum _
      _ ≤ 6 * m + k := Nat.add_le_add_left (hmax _) _

theorem raw_optimum_proof {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (k : ℕ)
    (h : HasOptimum (sourceScore F) k) :
    HasOptimum (targetScore fun i => rawBlock (F i) i) (6 * m + k) :=
  optimum_of_blocks F _ (fun a => a ∘ Sum.inl) (rawExtension F)
    (fun a i => raw_block_upper (F i) i a) (fun a i => raw_block_attain F i a) k h

theorem horn_optimum_proof {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (k : ℕ)
    (h : HasOptimum (sourceScore F) k) :
    (∀ i, (hornBlock (F i) i).all Clause2.horn = true) ∧
      HasOptimum (targetScore fun i => hornBlock (F i) i) (6 * m + k) :=
  ⟨fun i => horn_block_valid (F i) i,
    optimum_of_blocks F _ (fun a => a ∘ Sum.inl) (hornExtension F)
      (fun a i => horn_block_upper (F i) i a) (fun a i => horn_block_attain F i a) k h⟩

theorem monotone_gap_separation_proof (ρ : ℚ) (hρ : 35 / 36 < ρ) :
    ∃ ε : ℚ, 0 < ε ∧ 7 / 2 + (7 / 8 + ε) < (9 / 2) * ρ := by
  refine ⟨((9 / 2) * ρ - 35 / 8) / 2, ?_, ?_⟩ <;> linarith

theorem gap_separation_proof (ρ : ℚ) (hρ : 27 / 28 < ρ) :
    ∃ ε : ℚ, 0 < ε ∧ 5 / 2 + (7 / 8 + ε) < (7 / 2) * ρ := by
  refine ⟨((7 / 2) * ρ - 27 / 8) / 2, ?_, ?_⟩ <;> linarith

end Abrazo
