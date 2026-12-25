module

public import GIE.Slots.Classical

@[expose] public section

/-! # Hermitian and quadratic forms in the index estimate -/

namespace GIE.Slots.Roots

open GI GI.Simple GI.LogSquared.Models Matrix Module

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] {d : ℕ} (H : Roots T d)

include H

theorem unitary (h : ProjectiveUnitary.{0,0} T) : minIndex T ≤ d^40 := by
  obtain ⟨n,F,_,_,_,⟨z,hz⟩,⟨e⟩⟩ := h
  let a : specialUnitaryGroup (Fin n) F →* Matrix (Fin n) (Fin n) F :=
    { toFun := fun g => g.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hi : Function.Injective a := fun _ _ eq => Subtype.ext eq
  apply (matrixDegree a hi (projection e) (proj_onto e)).trans
  by_cases h : 20 ≤ Nat.card (Fin n)
  · exact H.paired (unitary_block hz h (projection e) (proj_ker e))
  apply H.small (by omega)
  apply (Hermitian.fixed_bound hz).trans
  refine Nat.pow_le_pow_left ?_ _
  by_cases hf : 4 ≤ Nat.card (Hermitian.fixed F)
  · obtain ⟨r,hr⟩ := Hermitian.plane_action (I := Fin n) hz
      (Hermitian.two_le (projection e) (proj_onto e)) hf
    exact H.field _ (LinearRoot.central r hr (projection e) (proj_ker e))
  have := H.four
  omega

open GI.Orthogonal in
theorem orthogonal (h : ProjectiveOrthogonal.{0,0} T) : minIndex T ≤ d^40 := by
  obtain ⟨F,V,_,_,_,_,_,Q,hQ,hn,⟨e⟩⟩ := h
  let _ := Module.Finite.of_finite (R := F) (M := V)
  have hμ := linearDegree (projection e) (proj_onto e)
  rw [natCard_eq_pow_finrank (K := F) (V := V)] at hμ
  apply hμ.trans
  by_cases h : 20 ≤ finrank F V
  · exact H.paired (orthogonal_block hQ h (projection e) (proj_onto e) (proj_ker e))
  apply H.small (by omega)
  apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) d)
  by_cases hf : 4 ≤ Nat.card F
  · obtain ⟨P⟩ := plane hQ hn
    have ht := P.dimension
    let _ := Module.Finite.of_finite (R := F) (M := P.rest)
    have hnt : Nontrivial P.rest := Module.finrank_pos_iff.mp (by omega : 0 < finrank F P.rest)
    obtain ⟨v,hv⟩ := exists_ne (0 : P.rest)
    obtain ⟨L,q,hl,_,hc⟩ := pullback (B := form P.tail) P.coords P.value
      (le_refl (omegaGroup Q)) (projection e) (proj_onto e) (proj_ker e)
    exact H.field F (Orthogonal.power hf hv hl q hc)
  have := H.four
  omega

theorem classicalFamily (h : ClassicalFamily T) : minIndex T ≤ d^40 :=
  h.elim H.linear fun h => h.elim H.symplectic fun h => h.elim H.unitary H.orthogonal

end GIE.Slots.Roots
