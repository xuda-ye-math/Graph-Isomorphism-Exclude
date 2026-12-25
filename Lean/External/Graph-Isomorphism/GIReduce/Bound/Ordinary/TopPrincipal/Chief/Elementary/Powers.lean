module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Basic

@[expose] public section

/-!
# The exponent of a normally generated abelian section

In an abelian normal subgroup the elements killed by the q-th
power form a normal subgroup of the ambient group. Its preimage
contains both the kernel and the normal closure of any lift.
-/

namespace GI.Vector.Affine.Frame.Chief

open Subgroup

theorem powers_of_lift {G H : Type*} [Group G] [Group H] (π : G →* H)
    {A : Subgroup H} [A.Normal] [IsMulCommutative A] {a : G} (ha : π a ∈ A)
    {q : ℕ} (hq : π a ^ q = 1) :
    ∀ x : (π.ker ⊔ normalClosure {a}).map π, x ^ q = 1 := by
  let T : Subgroup H := {
    carrier := {x | x ∈ A ∧ x ^ q = 1}
    one_mem' := ⟨A.one_mem,one_pow q⟩
    mul_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      have hc : Commute x y := setLike_mul_comm hx hy
      exact ⟨A.mul_mem hx hy,by rw [hc.mul_pow,hx',hy',one_mul]⟩
    inv_mem' := by
      rintro x ⟨hx,hx'⟩
      exact ⟨A.inv_mem hx,by rw [inv_pow,hx',inv_one]⟩ }
  have : T.Normal := by
    constructor
    rintro x ⟨hx,hx'⟩ g
    exact ⟨Subgroup.Normal.conj_mem _ hx _,by
      rw [conj_pow,hx',mul_one,mul_inv_cancel]⟩
  have hle : (π.ker ⊔ normalClosure {a}).map π ≤ T := by
    apply map_le_iff_le_comap.mpr
    exact sup_le (π.ker_le_comap T)
      (normalClosure_le_normal (Set.singleton_subset_iff.mpr ⟨ha,hq⟩))
  exact fun x => Subtype.ext (hle x.property).2

end GI.Vector.Affine.Frame.Chief
