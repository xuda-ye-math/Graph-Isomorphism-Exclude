module

public import GIReduce.LogSquared.Positions.TreeDualDetectFamily

@[expose] public section

/-! # Recognizing each perfect central lift in the ambient group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

theorem Large.transfer (u : Large b G) (e : G ≃* H) : Large b H := by
  have hz := Subgroup.map_center_eq e
  refine ⟨?_,?_⟩
  · exact u.size.trans_eq (Nat.card_congr (QuotientGroup.congr _ _ e hz).toEquiv)
  · intro y hy
    have h := u.alternative ((hull y).comap e.toMonoidHom)
    rcases h with h|h
    · apply False.elim
      apply hy
      rw [← hz]
      exact ⟨e.symm y,h (show e (e.symm y) ∈ hull y by
        rw [MulEquiv.apply_symm_apply]; exact (inner y).property),e.apply_symm_apply _⟩
    · exact comap_injective (f := e.toMonoidHom) e.surjective (h.trans (comap_top _).symm)

variable {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T] {p : G →* H}
    {f : T →* H}

theorem lifted (D : Lift p f) (hc : p.ker ≤ center G)
    (hs : 2^b < Nat.card T) : Large b D.L := by
  have e : Central D.L ≃* T :=
    (QuotientGroup.congr _ _ (MulEquiv.refl D.L) (by
      rw [D.kernel_center hc]
      exact Subgroup.map_id _)).trans (QuotientGroup.quotientKerEquivOfSurjective D.proj D.onto)
  refine ⟨hs.trans_eq (Nat.card_congr e.symm.toEquiv),?_⟩
  intro x hx
  apply D.minimal
  apply (normalClosure_normal.map D.proj D.onto).eq_bot_or_eq_top.resolve_left
  intro hb
  have h := (Subgroup.map_eq_bot_iff _).mp hb (inner x).property
  exact hx ((D.kernel_center hc).le h)

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
