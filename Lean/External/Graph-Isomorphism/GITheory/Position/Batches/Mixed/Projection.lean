module

public import GITheory.Position.Batches.Mixed.Split

@[expose] public section

/-!
# The complementary projection of the actual subgroup

The batch and retained-complement factors have disjoint supports.
Their elements commute, and a product decomposition is unique. Thus
the complementary component is a homomorphism on the kernel of the
cut observations. Its image gives the actual recursive subgroup.
-/

namespace GI.Position.Batches.Mixed.Layout

open WreathAction

universe v

variable {G X : Type v} {ι S : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group S] (A : Layout G X ι) (B : Finset X)

theorem batch_commute (m : A.batch B) (v : A.complement B) : Commute m.val v.val :=
  WreathAction.commute A.action A.ambient.subtype_injective
    ((inside_iff _ _ _).mp (le_refl (A.batch B))) m.property (A.complement_le B v.property)

theorem common_one {g : A.ambient} (hm : g ∈ A.batch B) (hv : g ∈ A.complement B) :
    g = 1 := by
  have he (x : X) : g.val.outer x = x ∧ g.val.base x = 1 := by
    by_cases hx : x ∈ B
    · exact (lock_iff _).mp (A.complement_le B hv) x hx
    · exact (within_iff _ _ _).mp hm x hx
  exact Subtype.ext (Wreath.ext (funext fun x => (he x).2)
    (Equiv.Perm.ext fun x => (he x).1))

theorem unique {v u : A.complement B} {m n : A.batch B} (h : v.val * m.val = u.val * n.val) :
    v = u ∧ m = n := by
  have he : u.val⁻¹ * v.val = n.val * m.val⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← h,mul_inv_cancel_right]
  have hm : u.val⁻¹ * v.val ∈ A.batch B :=
    he.symm ▸ (A.batch B).mul_mem n.property ((A.batch B).inv_mem m.property)
  have hv : u = v := Subtype.ext (inv_mul_eq_one.mp
    (A.common_one B hm ((A.complement B).mul_mem ((A.complement B).inv_mem u.property) v.property)))
  subst u
  exact ⟨rfl,Subtype.ext (mul_left_cancel h)⟩

variable (p : S →* A.ambient) (hp : ∀ g, Stable (p g).val.outer B)

def project : (A.observe B p hp).ker →* A.complement B where
  toFun := A.remaining B p hp
  map_one' := (A.unique B (u := 1) (n := 1) (m := A.part B p hp 1)
    (by rw [A.factorization,Subgroup.coe_one,map_one,Subgroup.coe_one,Subgroup.coe_one,mul_one])).1
  map_mul' g h := by
    apply (A.unique B (m := A.part B p hp (g*h))
      (n := A.part B p hp g * A.part B p hp h) ?_).1
    rw [A.factorization,Subgroup.coe_mul,map_mul,Subgroup.coe_mul,Subgroup.coe_mul,
      ← A.factorization B p hp g,← A.factorization B p hp h]
    rw [mul_assoc,← mul_assoc (A.part B p hp g).val,(A.batch_commute B _ _).eq,
      mul_assoc (A.remaining B p hp h).val, mul_assoc]

abbrev actual := (A.project B p hp).range

theorem split_actual (g : S) (hg : g ∈ (A.observe B p hp).ker) :
    ∃ v : A.actual B p hp, ∃ m : A.batch B, v.val.val*m.val = p g :=
  ⟨(A.project B p hp).rangeRestrict ⟨g,hg⟩, A.part B p hp ⟨g,hg⟩,A.factorization B p hp ⟨g,hg⟩⟩

end GI.Position.Batches.Mixed.Layout
