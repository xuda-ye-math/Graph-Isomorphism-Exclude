module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Rows
public import GITheory.Abelian.Realize.Blocks
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# Disjoint actions of the coordinate transporters

The action on row names factors through the top. To test the joint
kernel it suffices to test the top and the motions on these disjoint
copies. This avoids an action on the full direct product.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match.Common

open Subgroup Function GI.Faithful

variable {G Q I T : Type} [Group G] [Group Q] [Group T]
    {K : I → Type} [∀ i, Group (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    (M : Common π e T)

def permutation : G →* Equiv.Perm I where
  toFun g :=
    { toFun i := (M.move g i).1
      invFun i := (M.move g⁻¹ i).1
      left_inv i := by
        have h := congrArg Prod.fst (M.move_mul g⁻¹ g i)
        rw [inv_mul_cancel,M.move_one] at h
        exact h.symm
      right_inv i := by
        have h := congrArg Prod.fst (M.move_mul g g⁻¹ i)
        rw [mul_inv_cancel,M.move_one] at h
        exact h.symm }
  map_one' := Equiv.ext fun i => congrArg Prod.fst (M.move_one i)
  map_mul' g h := Equiv.ext fun i => by
    have h₁ := congrArg Prod.fst (M.move_mul g h i)
    exact h₁

theorem row_kernel : π.ker ≤ M.permutation.ker :=
  fun x hx => Equiv.ext fun i => congrArg Prod.fst (M.move_kernel ⟨x,hx⟩ i)

variable (hp : Surjective π)
include hp

def rows : Q →* Equiv.Perm I :=
  π.liftOfSurjective hp ⟨M.permutation,M.row_kernel⟩

theorem rows_apply (g : G) (i : I) : M.rows hp (π g) i = (M.move g i).1 := by
  have h : M.rows hp (π g) = M.permutation g :=
    π.liftOfRightInverse_comp_apply _ (rightInverse_surjInv hp) ⟨M.permutation,M.row_kernel⟩ g
  rw [h]
  rfl

omit hp

variable {w k : ℕ} (ρ : MulAut T →* Perm w)

def carry (g : G) (t : I × Fin w) : I × Fin w :=
  ((M.move g t.1).1,ρ (M.move g t.1).2 t.2)

theorem carry_one (t : I × Fin w) : M.carry ρ 1 t = t := by
  simp [carry,M.move_one]

theorem carry_mul (g h : G) (t : I × Fin w) :
    M.carry ρ (g*h) t = M.carry ρ g (M.carry ρ h t) := by
  simp only [carry,M.move_mul,map_mul,Equiv.Perm.mul_apply]

def transport : G →* Equiv.Perm (I × Fin w) where
  toFun g :=
    { toFun := M.carry ρ g
      invFun := M.carry ρ g⁻¹
      left_inv t := by rw [← M.carry_mul,inv_mul_cancel,M.carry_one]
      right_inv t := by rw [← M.carry_mul,mul_inv_cancel,M.carry_one] }
  map_one' := Equiv.ext (M.carry_one ρ)
  map_mul' g h := Equiv.ext (M.carry_mul ρ g h)

variable (u : I ≃ Fin k)

def letters : G →* Perm (k*w) :=
  (Wreath.blockLetters u w).permCongrHom.toMonoidHom.comp (M.transport ρ)

theorem letters_apply (g : G) (i : I) (z : Fin w) :
    M.letters ρ u g (Wreath.blockLetters u w (i,z)) =
      Wreath.blockLetters u w (M.carry ρ g (i,z)) := by
  change ((Wreath.blockLetters u w).permCongr (M.transport ρ g)) _ = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

def indices (hp : Surjective π) (u : I ≃ Fin k) : Q →* Perm k :=
  u.permCongrHom.toMonoidHom.comp (M.rows hp)

include hp in
theorem owner_action (g : G) (z : Fin (k*w)) :
    Wreath.disjointOwner u w (M.letters ρ u g z) =
      M.indices hp u (π g) (Wreath.disjointOwner u w z) := by
  obtain ⟨⟨i,z⟩,rfl⟩ := (Wreath.blockLetters u w).surjective z
  rw [M.letters_apply,Wreath.disjointOwner_eq,carry,Wreath.disjointOwner_eq]
  change _ = (u.permCongr (M.rows hp (π g))) _
  rw [Equiv.permCongr_apply,u.symm_apply_apply,M.rows_apply]

theorem letters_fixed (x : π.ker) (i : I) :
    (∀ z, Wreath.disjointOwner u w z = u i → M.letters ρ u x.val z = z) ↔
      ρ (MulAut.conj (M.atRow i x)) = 1 := by
  constructor
  · intro h
    refine Equiv.ext fun z => ?_
    have hz := h _ (Wreath.disjointOwner_eq u i z)
    rw [M.letters_apply,carry,M.move_kernel] at hz
    exact congrArg Prod.snd ((Wreath.blockLetters u w).injective hz)
  intro h z hz
  obtain ⟨⟨j,b⟩,rfl⟩ := (Wreath.blockLetters u w).surjective z
  rw [Wreath.disjointOwner_eq,u.injective.eq_iff] at hz
  subst j
  rw [M.letters_apply,carry,M.move_kernel,h]
  rfl

end GI.Abelian.Preliminary.Match.Common
