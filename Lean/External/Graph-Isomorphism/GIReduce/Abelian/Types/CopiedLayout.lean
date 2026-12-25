module

public import GIReduce.Abelian.Types.OwnerAction

@[expose] public section

/-!
# A direct chart layout on the copied presentation

The ordinary handler needs no faithful action of the denoted group.
A valid probe suffices for the two linked conditions. Slot ownership
and its action are fixed before any probe has been answered.
-/

namespace GI.Abelian.Types.Layer.LocalPoints.Scan

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable
open GI.Abelian.Preliminary

variable {F G V M I X : Type} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    {L : Layer σ ρ H I} {D : L.LocalPoints X} [Finite V]
    {Q : Type} [Group Q] [H.Normal] (r : D.Scan)
    [DecidableEq X] [DecidableEq (Index ρ H)] (labels : List (Index ρ H))
    (hn : labels.Nodup) (hf : ∀ i, i ∈ labels) (p : Projection H Q) (hs : Semisimple ρ H)
    {m : ℕ} (u : Q →* Equiv.Perm (Fin m))

variable (C : Cover.Chart (r.presentation labels hn hf p hs u).range Q (Index ρ H)
    (m + (r.carriers labels).length))
    (hπ : C.view.ρ.toPerm = (r.presentation labels hn hf p hs u).range.subtype)
    (hθ : ∀ z, C.top ((r.presentation labels hn hf p hs u).rangeRestrict z) = p.outer ρ z)

def layout : C.Layout where
  owner := r.labelOf (m := m) labels hn hf
  slots := p.slotMap ρ C
  equivariant := by
    intro g y
    obtain ⟨z,rfl⟩ := (r.presentation labels hn hf p hs u).rangeRestrict_surjective g
    rw [hπ,Projection.slotMap,MonoidHom.comp_apply,MonoidHom.comp_apply,hθ]
    exact r.label_action labels hn hf p hs u z y
  trivial := p.slotMap_trivial ρ C
  fixed _ := rfl

theorem layout_bounded (w : ℕ) (hw : ∀ i, Nat.card (D.Site i) ≤ w) :
    (r.layout labels hn hf p hs u C hπ hθ).Bounded w m := by
  let e := r.blocks (m := m) labels hn hf
  rintro (_|i)
  · exact (Ownership.top_size (D := D.Site) e).le.trans (le_max_right _ _)
  exact (Ownership.row_size (D := D.Site) e i).le.trans ((hw i).trans (le_max_left _ _))

variable [Finite I] [Fintype (Index ρ H)]

omit [Finite I] [Fintype (Index ρ H)] in
theorem layout_top :
    Nat.card {y // (r.layout labels hn hf p hs u C hπ hθ).owner y = none} = m :=
  Ownership.top_size (D := D.Site) _

theorem layout_linked
    {f : (r.presentation labels hn hf p hs u).range →* p.enlarged ρ}
    (hf' : ∀ z, f ((r.presentation labels hn hf p hs u).rangeRestrict z) = p.denote ρ z)
    (h : C.Valid f (p.top ρ) (p.kernelProduct ρ)) :
    (r.layout labels hn hf p hs u C hπ hθ).Linked h := by
  refine ⟨?_,p.clip_conjugate ρ C h⟩
  intro i k hk
  obtain ⟨z,hz⟩ := (r.presentation labels hn hf p hs u).rangeRestrict_surjective k.val
  have he : p.outer ρ z = 1 := (hθ z).symm.trans ((congrArg C.top hz).trans k.property)
  have hfix : ∀ y, r.labelOf (m := m) labels hn hf y = some i →
      r.presentation labels hn hf p hs u z y = y := by
    intro y hy
    have hv := hk y hy
    rw [hπ,← hz] at hv
    exact hv
  change p.kernelProduct ρ (Direct.toKernel f _ C.top h.top k) i = 1
  rw [p.coordinate_kernel]
  change ∀ v ∈ part i, (p.linear ρ).act (f k.val) v = v
  rw [← hz,hf']
  exact r.fixed_row labels hn hf p hs u z he i hfix

end GI.Abelian.Types.Layer.LocalPoints.Scan
