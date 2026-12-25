module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Roots
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Fill
public import GIMachine.First.Image.Operations

@[expose] public section

/-!
# Local kernel lists after filling the projected table

First compute and compress the kernel in the old cover. Transporting
that kernel back to the common base is conjugation by the deterministic
alignment. Each resulting list acts on its own row in the chart.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

namespace Query

variable (q : Query) (valid : q.a.gate) (z : q.Top)

abbrev rowKernel (i : q.a.labels) :=
  q.child.problem.fillKernel q.a.system q.a.base q.a.cells valid.1 z i

abbrev independent := q.child.problem.independentRows q.a.system q.a.base q.a.cells valid.1 z

theorem rowKernel_eq (i : q.a.labels) :
    (q.rowKernel valid z i).map q.fiberView =
      ((q.kernel z i).map q.localView).map
        (fun g => q.localView (q.align i) * g * (q.localView (q.align i))⁻¹) := by
  have he := q.child.problem.projectAtBase_map q.a.system q.a.cells valid.1 q.a.base i (q.target z i)
  have hm := congrArg (List.map q.localView) he
  rw [List.map_map,List.map_map] at hm
  unfold rowKernel GI.Vector.Homogeneous.Relative.fillKernel
  rw [List.map_map,List.map_map]
  refine hm.trans ?_
  apply List.map_congr_left
  intro g _
  change q.localView (q.align i * g * (q.align i)⁻¹) = _
  rw [map_mul,map_mul,map_inv]
  rfl

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

variable (valid : ∀ a, (x a).a.gate)
    (z : ∀ a, (x a).Top) (hz : Scan.Table Γ (fun a => (z a).val))
    (fit : ∀ a, (x a).topFits (z a))

include valid hz fit

theorem kernel (i : ∀ a, (x a).a.labels) (hi : Num Γ (fun a => label (x a).a (i a))) :
    PermList Γ (fun a => ((x a).kernel (z a) (i a)).map (x a).carrier) := by
  have hs := (h.kernels z hz i hi).compressed h.parent.degree
  apply Word.congr hs
  intro a
  let N := (x a).child.frame
  have e := (x a).kernel_eq (z a) (i a) (valid a) (fit a)
  apply congrArg (Codec.permutation (x a).n).list.put
  dsimp only
  rw [e]
  exact Window.compress_map (x a).carrier N.numberedDomain.faithful N.domain.member_iff
    groupMember_spec ((x a).lifts (z a) (i a)).kernel

theorem rowKernel (i : ∀ a, (x a).a.labels) (hi : Num Γ (fun a => label (x a).a (i a))) :
    PermList Γ (fun a => ((x a).rowKernel (valid a) (z a) (i a)).map (x a).fiberView) := by
  have v := h.locals (fun a => (x a).kernel (z a) (i a)) (h.kernel valid z hz fit i hi)
  have a := h.localAt (fun b => (x b).align (i b)) (h.align i hi)
  exact Word.congr (v.conjugates a h.parent.support) (fun b =>
    congrArg (Codec.permutation (x b).width).list.put ((x b).rowKernel_eq (valid b) (z b) (i b)).symm)

theorem independent : PermList Γ (fun a =>
    ((x a).independent (valid a) (z a)).map (x a).chart) := by
  let k := fun a => (labels (x a).a).length
  have hi := (Num.finIndex Γ k).congr (fun j => ((x j.1).label_get j.2).symm)
  exact h.insertAll (fun a => (x a).rowKernel (valid a) (z a))
    ((h.liftFin k).rowKernel (fun j => valid j.1) (fun j => z j.1) (hz.liftFin k)
      (fun j => fit j.1) (fun j => (labels (x j.1).a).get j.2) hi)

end Data

end GI.Quartic.Large.Linear.Jobs.Join
