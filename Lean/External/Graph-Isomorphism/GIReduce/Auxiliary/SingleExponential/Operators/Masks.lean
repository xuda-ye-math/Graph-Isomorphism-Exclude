module

public import GIReduce.Auxiliary.SingleExponential.Projection.Choice
public import GITheory.Auxiliary.SingleExponential.Operators.Requests

@[expose] public section

/-!
# Projections along independent permutation factors

For fixed scalars we omit the complementary block. Either projected
test is exactly the preimage of one two-unit request under masking.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open Recursion GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] {s : ℕ}
    (p : Parts G s I) (d : Finset I)

omit [DecidableEq I] in
scoped instance blockNormal : (p.block d).Normal where
  conj_mem a ha g i hi := by
    simp only [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,ha i hi,mul_one,mul_inv_cancel]

theorem cross_blocks {d e : Finset I} (h : Disjoint d e) :
    ∀ a ∈ p.block d, ∀ b ∈ p.block e, a*b = b*a :=
  fun a ha b hb => (p.commute h ⟨a,ha⟩ ⟨b,hb⟩).eq

theorem cross_compl : ∀ a ∈ p.block d, ∀ b ∈ p.block dᶜ, a*b = b*a :=
  cross_blocks p disjoint_compl_right

theorem recombine (g : G) : (p.mask dᶜ g).val * (p.mask d g).val = g :=
  (cross_compl p d _ (p.mask d g).property _ (p.mask dᶜ g).property).symm.trans (p.split_mul d g)

theorem all_masks {L : Subgroup G} (g : G) (h : ∀ i, (p.mask {i} g).val ∈ L) :
    g ∈ L := by
  have inside (t : Finset I) : (p.mask t g).val ∈ L := by
    induction t using Finset.induction_on with
    | empty =>
      have e : (p.mask ∅ g).val = 1 := by
        apply p.split.injective
        funext i
        simp [p.component]
      exact e.symm ▸ L.one_mem
    | @insert i t hi ih =>
      rw [Model.masked_insert p t g hi]
      exact L.mul_mem (h i) ih
  rw [← p.split_mul (∅ : Finset I) g]
  exact L.mul_mem (inside _) (inside _)

theorem whole {L : Subgroup G} (h : ∀ i, p.block {i} ≤ L) : L = ⊤ :=
  top_unique fun g _ => all_masks p g fun i => h i (p.mask {i} g).property

theorem linear {K : Type*} [Field K] (L : Subgroup G) :
    L ≤ (1 : G →* K ≃+* K).ker := fun _ _ => rfl

variable {K C V : Type*} [Field K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
    (P : Anchor (Coefficients.constant (K := K) (G := G) (C := C)) V)
variable [Finite C] (k : Type*) [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
    [Algebra k C] [IsScalarTower k K C] [Module.Finite k V]

theorem forward {x : V} (hx : P.read x = 1) (y : V) :
    (P.first (linear (p.block dᶜ))).solutions x y =
      (p.mask d) ⁻¹' (P.request k (linear _) (linear _) (cross_compl p d)).solutions x y := by
  ext g
  have e := P.reduce k (linear _) (linear _) (cross_compl p d) hx y
    (p.mask d g) (p.mask dᶜ g) 1
  rw [mul_one,recombine,inv_one,P.ρ.act_one] at e
  exact e

theorem backward {x : V} (hx : P.read x = 1) (y : V) :
    (P.second (linear (p.block dᶜ))).solutions x y =
      (p.mask d) ⁻¹' (P.flip.request k (linear _) (linear _) (cross_compl p d)).solutions x y := by
  ext g
  have e := P.reduce_flip k (linear _) (linear _) (cross_compl p d) hx y
    (p.mask d g) (p.mask dᶜ g) 1
  rw [mul_one,recombine,inv_one,P.ρ.act_one] at e
  exact e

end GI.Auxiliary.SingleExponential.Operators
