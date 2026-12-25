module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Roots

@[expose] public section

/-!
# Peeling off a simple root group

The commutator support puts the remaining positive root groups
in a normal subgroup of U. The simple reflection carries these
remaining groups into U and squares into H.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι) (h : D.Laws) (i : D.simple)
include h

theorem X_normalizes_rest : D.X i ≤ normalizer (D.rest i) := by
  apply le_normalizer_iff.mpr
  intro x hx
  have he : D.rest i ≤ (D.rest i).comap (MulAut.conj x).toMonoidHom := by
    refine iSup_le fun j => iSup_le fun hj => iSup_le fun hne => ?_
    intro y hy
    change x * y * x⁻¹ ∈ D.rest i
    exact (mul_mem_cancel_right (inv_mem (D.X_le_rest hj hne hy))).mp
      (h.support i j hj hne (commutator_mem_commutator hx hy))
  exact fun _ hy => he hy

theorem U_eq : D.U = D.rest i ⊔ D.X i := by
  refine le_antisymm ?_ (sup_le (D.rest_le_U i) (D.X_le_U (h.simple_pos i)))
  refine iSup_le fun j => iSup_le fun hj => ?_
  by_cases he : j = i.val
  · rw [he]
    exact le_sup_right
  exact (D.X_le_rest hj he).trans le_sup_left

theorem U_normalizes_rest : D.U ≤ normalizer (D.rest i) := by
  rw [D.U_eq h i]
  exact sup_le (D.rest i).le_normalizer (D.X_normalizes_rest h i)

theorem factor {u : G} (hu : u ∈ D.U) : ∃ v ∈ D.rest i, ∃ x ∈ D.X i, u = v*x := by
  change u ∈ (D.U : Set G) at hu
  rw [D.U_eq h i,coe_mul_of_right_le_normalizer_left _ _ (D.X_normalizes_rest h i)] at hu
  obtain ⟨v,hv,x,hx,he⟩ := hu
  exact ⟨v,hv,x,hx,he.symm⟩

theorem reflect_rest : conjSub (D.rep i).val (D.rest i) ≤ D.U := by
  simp only [rest,conjSub_iSup,h.action]
  exact iSup_le fun j => iSup_le fun hj => iSup_le fun hne =>
    D.X_le_U (h.preserve i j hj hne)

theorem flip_neg : D.σ (D.rep i) (D.neg i) = i.val := by
  rw [h.perm_neg,h.flip,h.involutive]

theorem rep_square : (D.rep i).val * (D.rep i).val ∈ D.H := by
  apply h.stabilizer (D.rep i * D.rep i)
  intro j hj
  rw [map_mul,Equiv.Perm.mul_apply]
  by_cases he : j = i.val
  · rw [he,h.flip,D.flip_neg h]
    exact h.simple_pos i
  apply h.preserve i _ (h.preserve i j hj he)
  intro he'
  have he'' := (D.σ (D.rep i)).injective (he'.trans (D.flip_neg h i).symm)
  exact (h.sign i).mp (he'' ▸ hj) (h.simple_pos i)

theorem rep_torus {x : G} (hx : x ∈ D.H) :
    (D.rep i).val * x * (D.rep i).val ∈ D.H := by
  have hs := le_normalizer_iff.mp (D.N_normalizes_H h) _ (D.rep i).property _ hx
  simpa only [mul_assoc,inv_mul_cancel_left] using D.H.mul_mem hs (D.rep_square h i)

end GI.Geck.Bruhat.Datum
