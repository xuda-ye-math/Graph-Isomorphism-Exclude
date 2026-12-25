module

public import GIMachine.First.Direct.Coordinate.Action
public import GIMachine.First.Affine.Chart.Number.Action

@[expose] public section

/-!
# Point action in a numbered simple component

The local rule numbers the restriction of conjugation to the first
simple factor. It applies to arbitrary bounds on the automorphism
order that justify the listed splitting mode.
-/

noncomputable section

namespace GI.RAM.First.Direct.Coordinate

open Formula GI.Tables GI.Tables.Fixed.Joint GI.Tables.Label GI.Tables.Label.Columns

section Geometry

variable {H : Type} [Group H] {d s : ℕ} {x : Section d s H} (w : x.Seed)

def numbered : Rule w w.order :=
  fun g hf => w.number.permCongr (Affine.Chart.Transport.turn w g hf).toEquiv

def smallColumn (cap : ℕ) (h : Nat.card (MulAut w.T) ≤ cap) : Column x :=
  Sparse.columnBy w.number w.split w.positive cap (.inl h)

theorem realizes_numbered (cap : ℕ) (h : Nat.card (MulAut w.T) ≤ cap) :
    Realizes w (numbered w) (smallColumn w cap h).points := by
  let := w.number.decidableEq
  let t := Sparse.marker w.number
  let δ := Affine.Chart.Transport.action x w.split
  have ht : t ≠ 1 := Sparse.nontrivial w.number
  intro g y
  let i := column y
  have hm := located w i g.val
  have htgt := Affine.Chart.Transport.target w (MulEquiv.refl _) w.split
    (Affine.Chart.Transport.split_insert w) t ht i _ g.val hm
  have hp := Affine.Chart.Transport.transport w (MulEquiv.refl _) w.split
    (Affine.Chart.Transport.split_insert w) t ht i _ g.val hm
  change tag (Factors.target δ t i g.val)
    (w.number (Factors.transport δ t ht i g.val (w.number.symm (point y)))) = _
  rw [show δ = _ from rfl,htgt,hp]
  rfl

end Geometry

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {u : ∀ i, Section (d i) (s i) (H i)}
    {w : ∀ i, (u i).Seed}

theorem readable_numbered (h : Given Γ u) (hs : Seeded Γ u w)
    (ho : Num Γ (fun i => (w i).order)) :
    Readable Γ (fun i => numbered (w i)) := by
  intro β Δ e r hr g hg hf
  have v := h.pull e r hr
  exact Affine.Chart.Number.sectionAction (fun i => u (e i)) (fun i => w (e i)) v.size
    (v.read _ v.lower) (hs.pull e r hr).root (ho.pull e r hr) g hg hf

end GI.RAM.First.Direct.Coordinate
