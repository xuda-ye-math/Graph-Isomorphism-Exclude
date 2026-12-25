module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Mask
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Layout

@[expose] public section

/-!
# Exact clipping on a synchronized attachment

The numbered presentation has separate top points and local points.
A row insertion with trivial entry at a site leaves that site fixed.
The paired-sift lemma then gives the precise permutation used when
returning to the ordinary procedure.
-/

namespace GI.Abelian.Types.Projection.Rows

open GI.Abelian.Preliminary GI.Faithful

variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    (S : p.Rows I) [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))

theorem insertion_fixed (f : I → H) (y : Fin (m + Fintype.card I * w))
    (h : ∀ i, rowOwner (I := I) (m := m) (w := w) y = some i → f i = 1) :
    S.numberRows T (S.separately f) y = y := by
  obtain ⟨a,rfl⟩ := (rowNumbering I m w).surjective y
  cases a with
  | inl x =>
    rw [S.numberRows_top,S.separately_outer]
    rfl
  | inr a =>
    obtain ⟨i,x⟩ := a
    have hi : f i = 1 := h i (Ownership.owner_right (rowNumbering I m w) i x)
    have hr : S.atRow (S.separately f) i = 1 := congrArg Subtype.val hi
    have hv : (S.localDisplay T).act ⟨i,x⟩ (S.separately f) = ⟨i,x⟩ := by
      change (⟨S.action.act i (S.outer (S.separately f)),
        (RightAction.ofPerm T).act x (S.atRow (S.separately f) i)⟩ : Σ _ : I, Fin w) = _
      rw [S.separately_outer,hr,RightAction.act_one,RightAction.act_one]
    have hu : (S.localDisplay T).act ⟨i,x⟩ (S.separately f)⁻¹ = ⟨i,x⟩ := by
      simpa only [hv] using (S.localDisplay T).act_inv ⟨i,x⟩ (S.separately f)
    erw [S.numberRows_apply,display,RightAction.sum_inr,hu]

theorem Roster.masked {S : p.Rows I} (B : S.Roster) [DecidableEq I] :
    (B.layout T).Masked := by
  refine Masking.masked S.separately (S.numberRows T) B.rows B.roots _ _
    B.complete B.generated (B.chart_view T) rfl ?_ (S.insertion_fixed T)
  intro z hz
  exact S.separately_range.ge ((B.chart_top T z).symm.trans hz)

end GI.Abelian.Types.Projection.Rows
