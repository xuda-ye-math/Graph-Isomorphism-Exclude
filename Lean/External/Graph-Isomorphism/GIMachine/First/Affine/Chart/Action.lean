module

public import GIMachine.First.Affine.Chart.Kernel
public import GIMachine.First.Affine.Chart.Large
public import GIMachine.First.Affine.Chart.Transport

@[expose] public section

/-!
# The two action tables selected by the order test

Both tables move a point by first finding the target copy, then
applying one permutation in that copy. The permutation table of a
right action uses the inverse of the supplied group element.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Job

open GI.Tables GI.Tables.Fixed GI.Tables.Label GI.Tables.Label.Columns

variable (z : Job) {a : ℕ} (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)

def smallColumn (hs : z.Small a) : Radical.Column z.B a :=
  ⟨z.U,z.step,.numbered z.w.numbered hs⟩

def largeColumn (hs : ¬ z.Small a) : Radical.Column z.B a :=
  ⟨z.U,z.step,.letters (z.w.letters (z.enough aut hs) (z.natural aut hs))⟩

theorem selected_small (hs : z.Small a) : z.column r aut = z.smallColumn hs := by
  change Radical.Column.mk z.U z.step
    (z.w.identifyOrder z.hd (aut z.d z.hd).order
      (Recognition.Work.search (Prefix.splitRates r a) z.d)).1 = _
  unfold Small at hs
  rw [Joint.Section.Seed.identifyOrder,dite_eq_left hs]
  rfl

theorem selected_large (hs : ¬ z.Small a) : z.column r aut = z.largeColumn aut hs := by
  change Radical.Column.mk z.U z.step
    (z.w.identifyOrder z.hd (aut z.d z.hd).order
      (Recognition.Work.search (Prefix.splitRates r a) z.d)).1 = _
  unfold Small at hs
  rw [Joint.Section.Seed.identifyOrder,dite_eq_right hs]
  rfl

def destination (i : z.w.Index) (g : z.x.P) : z.w.Index :=
  z.index (z.w.pos i * g)

def normalizer (i : z.w.Index) (g : z.x.P) : z.x.P :=
  z.w.pos i * g * (z.w.pos (z.destination i g))⁻¹

theorem fixed (i : z.w.Index) (g : z.x.P) :
    z.w.moved (z.normalizer i g) = z.w.T :=
  Transport.fixes z.w i _ g (z.index_eq _)

theorem small_point (hs : z.Small a) (i : z.w.Index) (u : Fin z.w.order) (g : z.x.P) :
    (z.smallColumn hs).space.action.act (tag i u) g =
      tag (z.destination i g) (z.numbered (z.normalizer i g) (z.fixed i g) u) := by
  let := z.w.number.decidableEq
  let δ := Transport.action z.step.context z.w.split
  let t := Joint.Sparse.marker z.w.number
  have ht := Joint.Sparse.nontrivial z.w.number
  have he := Transport.target z.w (MulEquiv.refl _) z.w.split
    (Transport.split_insert z.w) t ht i (z.destination i g) g (z.index_eq _)
  have hm := Transport.transport z.w (MulEquiv.refl _) z.w.split
    (Transport.split_insert z.w) t ht i (z.destination i g) g (z.index_eq _)
  change Factors.move δ t z.w.number g (tag i u) = _
  rw [Factors.move,column_tag,point_tag]
  change tag (Factors.target δ t i g)
    (z.w.number (Factors.transport δ t ht i g (z.w.number.symm u))) = _
  rw [he,hm]
  rfl

theorem large_point (hs : ¬ z.Small a) (i : z.w.Index) (u : Fin (z.size aut hs)) (g : z.x.P) :
    (z.largeColumn aut hs).space.action.act (tag i u) g =
      tag (z.destination i g) (z.letters aut hs (z.normalizer i g) (z.fixed i g) u) := by
  let c := z.w.letters (z.enough aut hs) (z.natural aut hs)
  have : IsSimpleGroup (Decode.Alt (z.size aut hs)) := alternatingGroup.isSimpleGroup c.enough
  have : Group.IsPerfect (Decode.Alt (z.size aut hs)) := GI.Alternating.perfect c.enough
  let δ := Transport.action z.step.context c.coordinates
  let v := z.enough aut hs
  have he := Transport.target z.w (z.natural aut hs) c.coordinates
    (Transport.split_iso_insert z.w _) (Letters.marker v) (Letters.marker_ne v)
    i (z.destination i g) g (z.index_eq _)
  have hm := Transport.transport z.w (z.natural aut hs) c.coordinates
    (Transport.split_iso_insert z.w _) (Letters.marker v) (Letters.marker_ne v)
    i (z.destination i g) g (z.index_eq _)
  change (Letters.points v δ).act (tag i u) g = _
  erw [Letters.points_tag,Letters.next,Letters.letter,he,hm]
  rfl

end GI.RAM.First.Affine.Chart.Job
