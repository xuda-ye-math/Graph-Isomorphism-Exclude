module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Descent
public import GIReduce.Auxiliary.SingleExponential.Layers.Section
public import GITheory.Auxiliary.SingleExponential.Layers.Matched

@[expose] public section

/-!
# Both label families on the faithful domain

The matrix groups used in a balanced record can have scalar kernels.
Descend to the original permutation label before calling any component
procedure. Use the displayed matrices in exactly the original order.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite

variable {w : Site} (t : w.Prepared) (r : t.Ready)

abbrev pickedLeft := picked w.localPair t.route.display.parts t.route.mask
  w.x.localList w.x.local_top

abbrev pickedRight := picked w.localPair t.route.display.parts t.route.maskᶜ
  w.x.localList w.x.local_top

abbrev selected := pairAt w.localPair t.route.display.parts t.route.mask
  w.x.localList w.x.local_top

theorem selected_label (g : w.x.K) : t.route.cut.relabel (t.selected g) = g :=
  pair_label _ _ _ _ _ g

theorem listed_left : w.x.localList.map t.pickedLeft = t.route.cut.L.list :=
  picked_order _ _ _ _ _

theorem listed_right : w.x.localList.map t.pickedRight = t.route.cut.R.list :=
  picked_order _ _ _ _ _

theorem same_left (a b : t.route.cut.L.group) (e : t.route.cut.L.label a = t.route.cut.L.label b)
    (v : (↥r.1)ˣ) :
    (t.equation.leftFamily r).allows a v ↔ (t.equation.leftFamily r).allows b v :=
  (r.2.val.source_iff w.field a v).trans
    ((t.route.cut.L.same w.j.A _ e t.model _).trans (r.2.val.source_iff w.field b v).symm)

theorem same_right (a b : t.route.cut.R.group) (e : t.route.cut.R.label a = t.route.cut.R.label b)
    (v : (↥r.1)ˣ) :
    (t.equation.rightFamily r).allows a v ↔ (t.equation.rightFamily r).allows b v :=
  (r.2.val.opposite_iff w.field a v).trans
    ((t.route.cut.R.same w.j.B _ e t.model.flip _).trans (r.2.val.opposite_iff w.field b v).symm)

def firstOnLabels :=
  (t.equation.leftFamily r).along t.route.cut.L.label (t.route.display.parts.mask t.route.mask)
    t.pickedLeft (picked_label _ _ _ _ _) (t.same_left r)

def secondOnLabels :=
  (t.equation.rightFamily r).along t.route.cut.R.label (t.route.display.parts.mask t.route.maskᶜ)
    t.pickedRight (picked_label _ _ _ _ _) (t.same_right r)

abbrev Labels := t.route.cut.L.group × t.route.cut.R.group

theorem first_iff (x : t.Labels) (v : (↥r.1)ˣ) :
    (t.firstOnLabels r).allows (t.route.cut.relabel x) v ↔
      (t.equation.leftFamily r).allows x.1 v :=
  t.same_left r (t.pickedLeft (t.route.cut.relabel x)) x.1
    ((picked_label w.localPair t.route.display.parts t.route.mask w.x.localList w.x.local_top
      (t.route.cut.relabel x)).trans (congrArg Prod.fst (t.route.cut.split x.1 x.2))) v

theorem second_iff (x : t.Labels) (v : (↥r.1)ˣ) :
    (t.secondOnLabels r).allows (t.route.cut.relabel x) v ↔
      (t.equation.rightFamily r).allows x.2 v :=
  t.same_right r (t.pickedRight (t.route.cut.relabel x)) x.2
    ((picked_label w.localPair t.route.display.parts t.route.maskᶜ w.x.localList w.x.local_top
      (t.route.cut.relabel x)).trans (congrArg Prod.snd (t.route.cut.split x.1 x.2))) v

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
