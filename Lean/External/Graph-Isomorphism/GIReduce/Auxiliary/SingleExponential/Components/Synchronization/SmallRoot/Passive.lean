module

public import GIReduce.Auxiliary.SingleExponential.Operators.Assembly

@[expose] public section

/-!
# Restoring the passive factor of a left-ideal comparison

A successful active element works with the whole passive subgroup.
The two factors commute on the original alphabet. No normality of
the passive stabilizer in the whole movement group is needed.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch GI.Position.BudgetTest
open GI.Auxiliary.Normalization GI.Auxiliary.SingleExponential.Operators

namespace Passive

variable {G X : Type} [Group G] [Group X] {K : Subgroup G} (f : X →* G)
    (comm : ∀ z ∈ K, ∀ x, z * f x = f x * z)

private theorem split {L : Subgroup G}
    (h : ∀ z ∈ K, ∀ x ∈ L, z*x = x*z) {g : G} :
    g ∈ K ⊔ L ↔ ∃ z ∈ K, ∃ x ∈ L, z*x = g := by
  have e : K ≤ Subgroup.centralizer (L : Set G) :=
    fun z hz x hx => (h z hz x hx).symm
  change g ∈ (↑(K ⊔ L) : Set G) ↔ _
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ (e.trans
    (Subgroup.centralizer_le_normalizer _))]
  exact Set.mem_mul

variable (l : List G) (hl : listGroup l = K)

def branch (r : G) (a : Option (GeneratorCoset X)) : Option (GeneratorCoset G) :=
  a.map fun z => ⟨l ++ z.generators.map f, f z.rep * r⟩

include comm hl

theorem member (r : G) (a : Option (GeneratorCoset X)) (g : G) :
    g ∈ answers (branch f l r a) ↔ ∃ z ∈ K, ∃ x ∈ answers a, z * f x * r = g := by
  cases a with
  | none =>
    change False ↔ ∃ z ∈ K, ∃ x ∈ (∅ : Set X), _
    simp
  | some a =>
    change g ∈ RightSet (listGroup (l ++ a.generators.map f)) (f a.rep * r) ↔
      ∃ z ∈ K, ∃ x ∈ RightSet (listGroup a.generators) a.rep, _
    rw [mem_rightSet,listGroup_append,hl,listGroup_map,split (by
      rintro z hz _ ⟨x,_,rfl⟩
      exact comm z hz x)]
    constructor
    · rintro ⟨z,hz,_,⟨x,hx,rfl⟩,e⟩
      refine ⟨z,hz,x*a.rep,(mul_mem_rightSet _ _ _).mpr hx,?_⟩
      rw [map_mul,← mul_assoc,mul_assoc,eq_mul_inv_iff_mul_eq.mp e]
    rintro ⟨z,hz,x,hx,rfl⟩
    refine ⟨z,hz,_,⟨x*a.rep⁻¹,hx,rfl⟩,?_⟩
    simp [mul_assoc]

theorem exact (r : G) (a : Option (GeneratorCoset X)) {S : Set G}
    (test : ∀ z ∈ K, ∀ x, z * f x * r ∈ S ↔ x ∈ answers a) :
    answers (branch f l r a) = S ∩ RightSet (K ⊔ f.range) r := by
  ext g
  rw [member f comm l hl,Set.mem_inter_iff,mem_rightSet,split (by
    rintro z hz _ ⟨x,rfl⟩
    exact comm z hz x)]
  constructor
  · rintro ⟨z,hz,x,hx,rfl⟩
    rw [mul_inv_cancel_right]
    exact ⟨(test z hz x).mpr hx,z,hz,_,⟨x,rfl⟩,rfl⟩
  rintro ⟨hg,z,hz,_,⟨x,rfl⟩,e⟩
  have u := eq_mul_inv_iff_mul_eq.mp e
  exact ⟨z,hz,x,(test z hz x).mp (u.symm ▸ hg),u⟩

end Passive

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
