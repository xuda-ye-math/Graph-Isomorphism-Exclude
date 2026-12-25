module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Tree
public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Linear
public import GITheory.Auxiliary.SingleExponential.Central.Comparison
public import GITheory.Auxiliary.SingleExponential.Central.FamilyWidth
public import GITheory.Auxiliary.SingleExponential.Operators.Rule
public import GITheory.Algebra.Finite.Blocks
public import GITheory.Algebra.Finite.InnerMatrix
public import Mathlib.RingTheory.SimpleRing.Field

@[expose] public section

/-!
# Batch comparison bridge and explicit `(D, D0)` dimension constants
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Central
open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.Projection
open GI.FiniteAlgebra GI.Position.Batches Module Matrix MulOpposite
open scoped Kronecker

/-! ## Section 6: Batch comparison bridge and explicit `(D, D0)` dimension constants -/

section BatchBridge

/-- Explicit exponent coefficient `D = 18990` for the PP 6·11 `lem::batch` comparison
dimension bound `M' ≤ 2 ^ (D * s + D0) * (ℓ * p^2)` over `k ≤ max 1 (s^2) * 2^(8*s)` children. -/
def batchExpD : ℕ := 18990

/-- Explicit constant exponent offset `D0 = 9` for the PP 6·11 `lem::batch` comparison
dimension bound. -/
def batchExpD0 : ℕ := 9

/-- Explicit large-level threshold constant `C = 121607` satisfying
`32 * batchExpD + 48 + 32 * batchExpD0 + 16 ≤ 5 * largeLevelC`. -/
def largeLevelC : ℕ := 121607

theorem largeLevelC_valid :
    32 * batchExpD + 48 + 32 * batchExpD0 + 16 ≤ 5 * largeLevelC := by
  decide

/-- Elementary square bound `max 1 (s^2) ≤ 2^(s + 1)` for all `s : ℕ`. -/
theorem max_one_sq_le_two_pow (s : ℕ) : max 1 (s ^ 2) ≤ 2 ^ (s + 1) := by
  induction s with
  | zero => decide
  | succ n ih =>
    rcases n with _ | _ | _ | m
    · decide
    · decide
    · decide
    · have h1 : (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := by
        calc
          (m + 4) ^ 2 = m * m + 8 * m + 16 := by ring
          _ ≤ 2 * (m * m) + 12 * m + 18 := by omega
          _ = 2 * (m + 3) ^ 2 := by ring
      have h2 : (m + 3) ^ 2 ≤ max 1 ((m + 3) ^ 2) := le_max_right _ _
      have h3 : 2 * (m + 3) ^ 2 ≤ 2 ^ (m + 4 + 1) := by
        calc
          2 * (m + 3) ^ 2 ≤ 2 * max 1 ((m + 3) ^ 2) := Nat.mul_le_mul_left 2 h2
          _ ≤ 2 * 2 ^ (m + 3 + 1) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 4 + 1) := by rw [mul_comm, ← pow_succ]
      exact max_le (Nat.one_le_two_pow) (h1.trans h3)

/-- Any child count `k ≤ max 1 (s^2) * 2^(8*s)` satisfies `k ≤ 2^(9*s + 1)`. -/
theorem children_bound {s k : ℕ} (hk : k ≤ max 1 (s ^ 2) * 2 ^ (8 * s)) :
    k ≤ 2 ^ (9 * s + 1) := by
  calc
    k ≤ max 1 (s ^ 2) * 2 ^ (8 * s) := hk
    _ ≤ 2 ^ (s + 1) * 2 ^ (8 * s) := Nat.mul_le_mul_right _ (max_one_sq_le_two_pow s)
    _ = 2 ^ (9 * s + 1) := by
      rw [← pow_add]
      congr 1
      omega

/-- Factorial bound `s! ≤ 2^(s^2)` for all `s : ℕ`. -/
theorem factorial_le_two_pow_sq (s : ℕ) : Nat.factorial s ≤ 2 ^ (s ^ 2) := by
  have h1 : Nat.factorial s ≤ s ^ s := Nat.factorial_le_pow s
  have h2 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  calc
    Nat.factorial s ≤ s ^ s := h1
    _ ≤ (2 ^ s) ^ s := Nat.pow_le_pow_left h2 s
    _ = 2 ^ (s ^ 2) := by rw [← pow_mul, sq]

/-- Binary tag width bound: `Nat.clog 2 n ≤ s^2` whenever `n ≤ s!`. -/
theorem clog_le_sq_of_le_factorial {s n : ℕ} (hn : n ≤ Nat.factorial s) :
    Nat.clog 2 n ≤ s ^ 2 :=
  Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr (hn.trans (factorial_le_two_pow_sq s))

/-- Bound on `Test` operator domain dimension `d + 3 ≤ 2^(16006*s + 1)` for `s ≥ 1`. -/
theorem test_dim_bound {s d r : ℕ} (hs : 1 ≤ s)
    (hd : d ≤ 2 ^ (16006 * s) + s + 10 + r) (hr : r ≤ s ^ 2) :
    d + 3 ≤ 2 ^ (16006 * s + 1) := by
  have hsq : s ^ 2 ≤ 2 ^ (s + 1) := (le_max_right 1 (s ^ 2)).trans (max_one_sq_le_two_pow s)
  have hsle : s ≤ 2 ^ (s + 1) := by
    calc
      s ≤ s ^ 2 := by nlinarith
      _ ≤ 2 ^ (s + 1) := hsq
  have hsum : s + 13 + s ^ 2 ≤ 2 ^ (16006 * s) := by
    have h13 : 13 ≤ 2 ^ (s + 3) := by
      have : 4 ≤ s + 3 := by omega
      calc
        13 ≤ 2 ^ 4 := by decide
        _ ≤ 2 ^ (s + 3) := Nat.pow_le_pow_right (by decide) this
    have h1 : s + s ^ 2 ≤ 2 ^ (s + 2) := by
      calc
        s + s ^ 2 ≤ 2 ^ (s + 1) + 2 ^ (s + 1) := Nat.add_le_add hsle hsq
        _ = 2 ^ (s + 1) * 2 := (mul_two _).symm
        _ = 2 ^ (s + 2) := (pow_succ 2 (s + 1)).symm
    have h2 : s + 13 + s ^ 2 ≤ 2 ^ (s + 4) := by
      calc
        s + 13 + s ^ 2 = (s + s ^ 2) + 13 := by ring
        _ ≤ 2 ^ (s + 2) + 2 ^ (s + 3) := Nat.add_le_add h1 h13
        _ ≤ 2 ^ (s + 3) + 2 ^ (s + 3) :=
            Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _
        _ = 2 ^ (s + 3) * 2 := (mul_two _).symm
        _ = 2 ^ (s + 4) := (pow_succ 2 (s + 3)).symm
    exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    d + 3 ≤ 2 ^ (16006 * s) + (s + 13 + s ^ 2) := by omega
    _ ≤ 2 ^ (16006 * s) + 2 ^ (16006 * s) := Nat.add_le_add_left hsum _
    _ = 2 ^ (16006 * s + 1) := by rw [pow_succ, mul_two]

/-- Bound on `P × U` dimension over the center field `K_i`:
`p + u ≤ 2^(1483*s + 3) * k * p`. -/
theorem batch_space_dim_bound {s p L u k : ℕ} (hk : 1 ≤ k)
    (hL : L ≤ k * p) (hu : u ≤ L * 2 ^ (1483 * s + 2)) :
    p + u ≤ 2 ^ (1483 * s + 3) * k * p := by
  have hp : p ≤ 2 ^ (1483 * s + 2) * k * p := by
    have h1 : 1 ≤ 2 ^ (1483 * s + 2) * k :=
      Nat.mul_pos (Nat.two_pow_pos _) hk
    simpa only [one_mul] using Nat.mul_le_mul_right p h1
  have hu' : u ≤ 2 ^ (1483 * s + 2) * k * p := by
    calc
      u ≤ L * 2 ^ (1483 * s + 2) := hu
      _ ≤ (k * p) * 2 ^ (1483 * s + 2) := Nat.mul_le_mul_right _ hL
      _ = 2 ^ (1483 * s + 2) * k * p := by ring
  calc
    p + u ≤ 2 ^ (1483 * s + 2) * k * p + 2 ^ (1483 * s + 2) * k * p := Nat.add_le_add hp hu'
    _ = (2 ^ (1483 * s + 2) * 2) * k * p := by ring
    _ = 2 ^ (1483 * s + 3) * k * p := by rw [← pow_succ]

/-- General prime-field dimension bound for one vectorized `Central.Comparison` request
over `k ≥ 1` children: `M' ≤ 2^(18972*s + 7) * k^2 * (ℓ * p^2)`. -/
theorem batch_comparison_dim_general {s p L u d r k ℓ : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hL : L ≤ k * p) (hu : u ≤ L * 2 ^ (1483 * s + 2))
    (hd : d ≤ 2 ^ (16006 * s) + s + 10 + r) (hr : r ≤ s ^ 2) :
    ℓ * ((d + 3) * (p + u) ^ 2) ≤ 2 ^ (18972 * s + 7) * k ^ 2 * (ℓ * p ^ 2) := by
  have h1 := test_dim_bound hs hd hr
  have h2 := batch_space_dim_bound hk hL hu
  have h3 : (p + u) ^ 2 ≤ (2 ^ (1483 * s + 3) * k * p) ^ 2 := Nat.pow_le_pow_left h2 2
  calc
    ℓ * ((d + 3) * (p + u) ^ 2)
        ≤ ℓ * (2 ^ (16006 * s + 1) * (2 ^ (1483 * s + 3) * k * p) ^ 2) :=
          Nat.mul_le_mul_left ℓ (Nat.mul_le_mul h1 h3)
    _ = (2 ^ (16006 * s + 1) * (2 ^ (1483 * s + 3)) ^ 2) * k ^ 2 * (ℓ * p ^ 2) := by ring
    _ = 2 ^ (18972 * s + 7) * k ^ 2 * (ℓ * p ^ 2) := by
          rw [← pow_mul, ← pow_add]
          congr 2
          ring

/-- Explicit prime-field dimension bound for PP 6·11 `lem::batch` over
`1 ≤ k ≤ max 1 (s^2) * 2^(8*s)` children:
`M' ≤ 2^(batchExpD * s + batchExpD0) * (ℓ * p^2)` with `batchExpD = 18990`, `batchExpD0 = 9`. -/
theorem batch_comparison_dim_bound {s p L u d r k ℓ : ℕ}
    (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hk : k ≤ max 1 (s ^ 2) * 2 ^ (8 * s))
    (hL : L ≤ k * p) (hu : u ≤ L * 2 ^ (1483 * s + 2))
    (hd : d ≤ 2 ^ (16006 * s) + s + 10 + r) (hr : r ≤ s ^ 2) :
    ℓ * ((d + 3) * (p + u) ^ 2) ≤ 2 ^ (batchExpD * s + batchExpD0) * (ℓ * p ^ 2) := by
  have hk2 : k ^ 2 ≤ (2 ^ (9 * s + 1)) ^ 2 := Nat.pow_le_pow_left (children_bound hk) 2
  calc
    ℓ * ((d + 3) * (p + u) ^ 2)
        ≤ 2 ^ (18972 * s + 7) * k ^ 2 * (ℓ * p ^ 2) :=
          batch_comparison_dim_general hs hk1 hL hu hd hr
    _ ≤ 2 ^ (18972 * s + 7) * (2 ^ (9 * s + 1)) ^ 2 * (ℓ * p ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk2)
    _ = 2 ^ (batchExpD * s + batchExpD0) * (ℓ * p ^ 2) := by
          rw [← pow_mul, ← pow_add]
          congr 2
          simp only [batchExpD, batchExpD0]
          ring

/-- Plugging `(batchExpD, batchExpD0, largeLevelC)` directly into
`Tree.large_level_same_budget` yields `b * M' ^ 16 ≤ m ^ 16` for every large-level
PP 6·11 batch comparison request. -/
theorem batch_large_level_budget {s A B b size m M' : ℕ}
    (hs : 1 ≤ s)
    (hpaid : A * size ^ 2 ≤ 2 ^ (3 * s + 1) * m ^ 2)
    (hB : B ≤ A ^ 2)
    (hb7 : b ^ 7 ≤ B ^ 8)
    (hdim : M' ≤ 2 ^ (batchExpD * s + batchExpD0) * size)
    (hbig : 2 ^ (largeLevelC * s) ≤ b) :
    b * M' ^ 16 ≤ m ^ 16 :=
  large_level_same_budget hs hpaid hB hb7 hdim hbig largeLevelC_valid

/-- Vectorized comparison bridge: for a `Central.Encoding.Exact` rule `R` encoding
a batch prescription `allow` on `W` inside `U` via `ι`, the unital extended rule
`Comparison.extend R N N' ι` is equivalent via `Operators.Rule.anchor` to simultaneous
comparison of `N` and `N'` by a center unit `X` and an allowed batch unit `Y`. -/
theorem batch_comparison_anchor_iff {K G D P W U : Type} [Field K] [Group G] [Finite G]
    [AddCommGroup D] [Module K D] [AddCommGroup P] [Module K P]
    [AddCommGroup W] [Module K W] [Finite W]
    [AddCommGroup U] [Module K U] [Finite U]
    {Ω : Type} [Fintype Ω] {ρ : RightAction G Ω} {ops : Ω → End K U}
    {ι : W →ₗ[K] U} {allow : G → End K W → Prop}
    (hex : Central.Encoding.Exact ρ ops ι allow)
    (N N' : P →ₗ[K] W) (g : G) :
    let R := Central.Encoding.rule ρ ops
    let E := Central.Comparison.extend R N N' ι
    (∃ Z : (RowEnd K (P × U))ˣ,
      (E.anchor (0, 1, 0, 0) fun h => by
        change (R.action.act h 0, (1, 0, 0)) = (0, 1, 0, 0)
        rw [map_zero]).move g Z E.left = E.right) ↔
    ∃ (X : (RowEnd K P)ˣ) (Y : (RowEnd K W)ˣ),
      allow g Y.val.unop ∧ ∀ p, Y.val.unop (N p) = N' (X.val.unop p) := by
  intro R E
  have h1 : (∃ Z : (RowEnd K (P × U))ˣ,
      (E.anchor (0, 1, 0, 0) fun h => by
        change (R.action.act h 0, (1, 0, 0)) = (0, 1, 0, 0)
        rw [map_zero]).move g Z E.left = E.right) ↔
      ∃ Z : (RowEnd K (P × U))ˣ, Central.Comparison.Valid E g Z := by
    refine exists_congr fun Z => ?_
    exact E.anchor_iff (0, 1, 0, 0) _ g Z
  rw [h1, Central.Comparison.exists_iff]
  constructor
  · rintro ⟨X, V, hV, hN⟩
    obtain ⟨Y, hallow, hover⟩ := hex.restrict_unit hV
    refine ⟨X, Y, hallow, fun p => hex.injective ?_⟩
    rw [← hover (N p), hN p]
  · rintro ⟨X, Y, hallow, hN⟩
    obtain ⟨V, hV, hover⟩ := (hex.unit_iff g Y).mp hallow
    refine ⟨X, V, hV, fun p => ?_⟩
    rw [hover (N p), hN p]

/-- Exact prime-field dimension of the vectorized `Central.Comparison` space
`Test K D →ₗ[K] RowEnd K (P × U)` over a subfield `F` of `K`. -/
theorem batch_vectorized_finrank (F K D P U : Type) [Field F] [Field K] [Algebra F K]
    [Module.Finite F K]
    [AddCommGroup D] [Module K D] [Module.Finite K D]
    [AddCommGroup P] [Module K P] [Module.Finite K P]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [Module F (Central.Comparison.Test K D →ₗ[K] RowEnd K (P × U))]
    [IsScalarTower F K (Central.Comparison.Test K D →ₗ[K] RowEnd K (P × U))] :
    finrank F (Central.Comparison.Test K D →ₗ[K] RowEnd K (P × U)) =
      finrank F K * ((finrank K D + 3) * (finrank K P + finrank K U) ^ 2) := by
  rw [← Module.finrank_mul_finrank F K, Pencil.dimension]
  have htest : finrank K (Central.Comparison.Test K D) = finrank K D + 3 := by
    unfold Central.Comparison.Test
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  have hend : finrank K (RowEnd K (P × U)) = (finrank K P + finrank K U) ^ 2 := by
    have hop : finrank K (RowEnd K (P × U)) = finrank K (End K (P × U)) :=
      (MulOpposite.opLinearEquiv K).symm.finrank_eq
    rw [hop, Module.finrank_linearMap, Module.finrank_prod, sq]
  rw [htest, hend]

end BatchBridge

end GI.Auxiliary.SingleExponential.Components.Synchronization
