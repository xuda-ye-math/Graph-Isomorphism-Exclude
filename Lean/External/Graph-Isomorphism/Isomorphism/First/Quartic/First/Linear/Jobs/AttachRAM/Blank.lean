module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Trial

@[expose] public section

/-!
# The erased comparison on a blank chart

The action of the top may be nontrivial. Erasing all factor labels
retains both lists of generators and the invisible denominator. Its
ordinary register has one owner value and sends every kernel element
to the identity.
-/

noncomputable section


namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM

namespace Trial

variable (x : Trial)

variable (hb : x.blank)

abbrev erased := (x.valid.erased (x.valid.blank_iff.mp hb)).plain_cut
abbrev eraseGeometry := x.valid.erasedGeometry (x.valid.blank_iff.mp hb) x.action x.degree
abbrev j := (x.erased hb).job x.B x.gen x.gamma x.z
abbrev F := (x.erased hb).frame x.B x.gen x.gamma x.z x.C.erasedLayout (x.eraseGeometry hb)
abbrev terminal : Gate.Input := ⟨⟨x.d,x.hd,x.j hb⟩,x.F hb,x.measure⟩
abbrev recovered := Cover.Chart.Cut.recover x.C.invisible x.z

theorem erased_zero (a : Fin (x.F hb).m) (g : (x.F hb).kernel) :
    (x.F hb).lift a g = 1 := by
  change (x.erased hb).lift (x.C.eraseRows.slotIndex.symm a) g = 1
  cases x.C.eraseRows.slotIndex.symm a with
  | none => rfl
  | some i => exact nomatch i

theorem slots : (x.F hb).m = 1 := rfl

theorem owner (i : Fin x.n) : ((x.F hb).owner i).val = 0 := rfl

def BlankAnswer (l : Script) (b : Tables.Answer x.H) : Prop :=
  ∃ a : (x.j hb).Reply, Callback.Describes (x.terminal hb) l ((x.j hb).encodeReply a) ∧
    b = x.C.packed (x.recovered a)

namespace Input

section
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]
variable {α β : Type} {Γ : Formula.Context α} {x : α → Trial} (h : Input Γ x)

include h

theorem reduce (l : ∀ i, List (x i).H)
    (hl : PermList Γ (fun i => (l i).map (x i).H.subtype)) :
    PermList Γ (fun i => ((x i).C.view.reduce (l i)).map (x i).H.subtype) := by
  apply Word.congr (hl.compressed h.data.degree)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (x i).C.view (x i).H.subtype (x i).H.subtype_injective (l i)).symm

theorem reducedCoset (v : ∀ i, GeneratorCoset (x i).H)
    (hv : Word Γ (fun i => coset (x i).H.subtype (v i))) :
    Word Γ (fun i => coset (x i).H.subtype
      (Cover.Chart.Cut.shorter (x i).C (Cover.saturate (x i).C.invisible (v i)))) := by
  have hw := Replies.saturate (fun i => (x i).H.subtype) h.data.degree (fun i => (x i).C.invisible)
    v h.invisible hv
  obtain ⟨hg,hr⟩ := parts (fun i => (x i).H.subtype)
    (fun i => Cover.saturate (x i).C.invisible (v i)) h.data.degree hw
  exact Word.append (h.reduce _ hg) hr

variable (empty : ∀ i, (x i).blank)

theorem eraseKey : Word Γ (fun i => FrameTable.Promotion.key ((x i).F (empty i)).owner) :=
  Layers.Visible.writeKey (o := fun i => ((x i).F (empty i)).owner) h.data.degree
    (Num.const _ 1) (Num.const _ 0)

theorem eraseTop : TopData Γ (fun i => (x i).F (empty i)) := by
  have hB := h.reduce (fun i => (x i).B) h.cover
  exact ⟨h.data.topDegree,Atom.Lift.transfer (fun i => (x i).H.subtype) (fun i => (x i).readout)
    (fun i => (x i).H.subtype_injective) (fun i => (x i).B)
    (fun i => (x i).C.view.reduce (x i).B) (fun i => (x i).gen) h.data.degree h.data.topDegree
    h.cover h.top hB⟩

theorem eraseFrame : Word Γ (fun i => packet ((x i).F (empty i))) :=
  Blank.frame (F := fun i => (x i).F (empty i)) h.data.degree
    (fun i => (x i).erased_zero (empty i))
    (h.reduce (fun i => (x i).C.roots) h.roots)
    (h.reduce (fun i => (x i).C.invisible) h.invisible)
    (h.eraseKey empty) (h.reduce (fun i => (x i).B) h.cover)
    (h.reducedCoset (fun i => (x i).z.right) h.right)
    (h.reducedCoset (fun i => (x i).z.left) h.left)

theorem eraseReturn (a : ∀ i, ((x i).j (empty i)).Reply)
    (ha : Word Γ (fun i => ((x i).j (empty i)).encodeReply (a i))) :
    Word Γ (fun i => reply (x i).H.subtype ((x i).C.packed ((x i).recovered (a i)))) :=
  h.packed (fun i => (x i).recovered (a i))
    (Replies.filter (fun i => (x i).H.subtype) (fun i => (x i).H.subtype_injective) h.data.degree
      (fun i => (x i).C.invisible) (fun i => (x i).z.left) h.invisible h.left a ha)

end

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]
variable {α β : Type} {Γ : Formula.Context α} {x : α → Trial} (h : Input Γ x)

include h

variable (empty : ∀ i, (x i).blank)

theorem eraseKnown : Callback.Known Γ (fun i => (x i).terminal (empty i)) :=
  ⟨h.degree,h.work,h.data.measure.put.append (ChildTop.write (h.eraseTop empty) (h.eraseFrame empty))⟩

theorem runBlank (W : Traversal) (l : α → Script) (b : ∀ i, Tables.Answer (x i).H)
    (ans : ∀ i, (x i).BlankAnswer (empty i) (l i) (b i)) :
    Plays Γ l (fun i => reply (x i).H.subtype (b i)) := by
  choose a desc he using ans
  have hw := (h.eraseKnown empty).run W desc
  apply Plays.finish hw
  intro β e recv
  apply ((h.reindex e).eraseReturn (fun i => empty (e i)) (fun i => a (e i)) recv).congr
  intro i
  exact congrArg (reply (x (e i)).H.subtype) (he (e i)).symm

end Input

end Trial

end GI.Quartic.Large.Linear.Jobs.AttachRAM
