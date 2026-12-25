module

public import GIE.Slots.Index
public import GITheory.LogSquared.Models.PairedWitness
public import GITheory.Group.Classification.Estimate

@[expose] public section

/-!
# One root bound for all ranks

A paired block contains SL₂ over a field extension. The degree of this
extension is a fixed fraction of the natural dimension. The small
ranks use the ordinary root field, or its fixed field in the unitary case.
-/

namespace GIE.Slots

open GI GI.Simple GI.LogSquared.Models Matrix Module
open scoped MatrixGroups

structure Roots (T : Type) [Group T] (d : ℕ) : Prop where
  four : 4 ≤ d
  field : ∀ (F : Type) [Field F] [Finite F], PowerScalars T F 2 → Nat.card F ≤ d

variable {T F G : Type} [Group T] [Field F] [Finite F] [Group G] {d m : ℕ}

def projection (e : G ⧸ Subgroup.center G ≃* T) : G →* T :=
  e.toMonoidHom.comp (QuotientGroup.mk' _)

theorem proj_onto (e : G ⧸ Subgroup.center G ≃* T) :
    Function.Surjective (projection e) :=
  e.surjective.comp (QuotientGroup.mk'_surjective _)

theorem proj_ker (e : G ⧸ Subgroup.center G ≃* T) :
    (projection e).ker ≤ Subgroup.center G := by
  intro g h
  exact (QuotientGroup.eq_one_iff _).mp (e.map_eq_one_iff.mp h)

namespace Roots

variable (H : Roots T d)

include H in
theorem paired (h : PairedWitness T F m) : Nat.card F ^ m ≤ d^40 := by
  obtain ⟨hm,k,hk,u,hc⟩ := h
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨E,_,_,i,hi,size⟩ := ClassicalGroup.extension F k
  have he := H.field E (LinearRoot.central i hi u hc)
  rw [size] at he
  have := H.four
  calc
    _ ≤ Nat.card F ^ (k*8) := Nat.pow_le_pow_right Nat.card_pos (by omega)
    _ ≤ d^8 := by rw [pow_mul]; exact Nat.pow_le_pow_left he _
    _ ≤ d^40 := Nat.pow_le_pow_right (by omega) (by decide)

include H in
omit [Field F] [Finite F] in
theorem small (h : m < 20) (hf : Nat.card F ≤ d^2) : Nat.card F ^ m ≤ d^40 := by
  have := H.four
  apply (Nat.pow_le_pow_left hf m).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

variable [Finite T] [IsSimpleGroup T]

include H in
theorem linear (h : ProjectiveLinear.{0,0} T) : minIndex T ≤ d^40 := by
  obtain ⟨n,E,_,_,⟨e⟩⟩ := h
  let a : SL(n+2,E) →* Matrix (Fin (n+2)) (Fin (n+2)) E :=
    { toFun := fun g => g.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hi : Function.Injective a := fun _ _ eq => Subtype.ext eq
  have hμ := matrixDegree a hi (projection e) (proj_onto e)
  rw [Nat.card_fin] at hμ
  apply hμ.trans
  by_cases h : 20 ≤ n+2
  · exact H.paired (linear_block h (by omega : n+2 ≤ 2*(n+2)) (projection e) (proj_ker e))
  have hb := H.field E ((PowerScalars.projective (Fin (n+2)) E).map e.toMonoidHom e.injective)
  have := H.four
  exact H.small (by omega) (hb.trans (Nat.le_self_pow (by decide : 2 ≠ 0) d))

include H in
theorem symplectic (h : ProjectiveSymplectic.{0,0} T) : minIndex T ≤ d^40 := by
  obtain ⟨E,L,_,_,_,_,_,ℓ,q,_,hq,hc⟩ := h.cover
  have he := H.field L (LinearRoot.central (Symplectic.includeSL ℓ) (Symplectic.injective ℓ) q hc)
  have hh := linearDegree q hq
  rw [Nat.card_prod] at hh
  have := H.four
  exact (hh.trans (Nat.mul_le_mul he he)).trans
    (by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide))

end Roots
end GIE.Slots
