module

public import GITheory.Group.Height.Outer.PSU.Levi.Irreducible
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# A normal subgroup with p-group middle image

The common fixed space is invariant under the entire line stabilizer.
A p-group on the middle vector space in the defining characteristic
fixes a nonzero vector. Irreducibility makes the whole image trivial.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]
    (N : Subgroup (parabolic ι F))

def fixedSpace : Submodule F (ι → F) where
  carrier := {x | ∀ g ∈ N, representation g x = x}
  zero_mem' := fun g _ => map_zero _
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add, hx g hg, hy g hg]
  smul_mem' := by
    intro a x hx g hg
    rw [map_smul, hx g hg]

theorem stable_fixed (hn : N.Normal) (g : parabolic ι F) (x : ι → F)
    (hx : x ∈ fixedSpace N) : representation g x ∈ fixedSpace N := by
  intro h hh
  have hu := hn.conj_mem h hh g⁻¹
  rw [inv_inv] at hu
  have he := congrArg (representation g) (hx _ hu)
  rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, mul_inv_cancel_left,
    map_mul, mul_apply_eq_comp] at he
  exact he

omit [StarRing F] in
theorem vector_card [Finite F] [Nonempty ι] :
    ringChar F ∣ Nat.card (ι → F) := by
  let _ := Fintype.ofFinite F
  have hf : ringChar F ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff F _ _).mp (Nat.cast_card_eq_zero F)
  rw [Nat.card_fun]
  exact hf.trans (dvd_pow_self _ Nat.card_pos.ne')

variable [Finite F] [Nonempty ι]

theorem nonzero_fixed (hp : IsPGroup (ringChar F) (N.map representation)) :
    ∃ x ∈ fixedSpace N, x ≠ 0 := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let P := N.map representation
  let _ : MulAction P (ι → F) := {
    smul := fun g x => g.val x
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have h₀ : (0 : ι → F) ∈ MulAction.fixedPoints P (ι → F) := fun g => map_zero g.val
  obtain ⟨x,hx,he⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (ι → F) vector_card h₀
  exact ⟨x,fun g hg => hx ⟨_, g, hg, rfl⟩,he.symm⟩

theorem normal_kernel {z : F} (hz : star z ≠ z) (hn : N.Normal)
    (hp : IsPGroup (ringChar F) (N.map representation)) :
    N ≤ representation.ker := by
  obtain ⟨x,hx,he⟩ := nonzero_fixed N hp
  have ht := irreducible (fixedSpace N) (stable_fixed N hn) hz hx he
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.ext
  intro y
  have hy : y ∈ fixedSpace N := ht.symm ▸ Submodule.mem_top
  exact hy g hg

end GI.Height.OuterBudget.Unitary.Levi
