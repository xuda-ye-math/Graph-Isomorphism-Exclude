module

public import Isomorphism.LogSquared.PerfectRAM.Size
public import Isomorphism.Quartic.Affine.Recognize.Result

@[expose] public section

/-! # Reading the lifted three-cycle above the order threshold -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.ShortRead

namespace Fields
variable {u : α → Source} (h : Fields Γ u)
    (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))
variable (hp : Num Γ (fun i => (Scales.mk (u i).d).P))

open Affine.Seed.Recognition (frame)
theorem hit_word (s : Source) (b : s.w.Row) (hc : s.w.Large (s.label b))
    (g : s.lift b) :
    (Codec.permutation _).put ((frame s.w (s.label b) hc).act g) =
      (Codec.permutation _).put (s.act g.val) :=
  (Affine.Seed.Recognition.table s.view g.val).symm

set_option maxHeartbeats 400000 in
theorem hit_lift (s : Source) (b : s.w.Row) (hc : s.w.Large (s.label b)) (main : GI.CFSG) :
    (frame s.w (s.label b) hc).hit.g =
      (GI.LogSquared.Affine.large s.w (s.label b) main hc).lift := by
  unfold GI.LogSquared.Affine.large
  rfl

include h hj in
theorem large_hit (main : GI.CFSG) (hd : Num Γ (fun i => (u i).d))
    (hc : ∀ i, (u i).w.Large ((u i).label (j i))) :
    Scan.Table Γ (fun i => (u i).act
      (GI.LogSquared.Affine.large (u i).w ((u i).label (j i)) main (hc i)).lift.val) := by
  have known := h.seed.recognition_ready (fun i => (u i).label (j i))
    hd (h.factorGens j hj) hc
  apply Word.congr known.hit
  intro i
  dsimp only
  rw [← hit_lift (u i) (j i) (hc i) main]
  generalize (frame (u i).w ((u i).label (j i)) (hc i)).hit.g = g
  exact hit_word (u i) (j i) (hc i) g

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
