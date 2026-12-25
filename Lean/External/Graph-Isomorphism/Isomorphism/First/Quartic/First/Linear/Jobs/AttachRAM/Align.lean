module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Scene
public import GIMachine.Quartic.Affine.Norm.Find

@[expose] public section

/-!
# Deterministic alignment inside the local kernel

The source orders the orbit using the original roots, then takes the
first representative carrying the base label to the target. A label
test uses the numbered joint action, while the actual representative
remains a permutation on the parent cover.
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

variable (q : Query)

abbrev reps := q.child.problem.candidates q.a.system q.a.base
abbrev align (i : q.a.labels) := q.child.problem.align q.a.system q.a.base i
abbrev localView := q.child.problem.localPart
abbrev topView := q.child.problem.output

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

theorem reps : PermList Γ (fun a => (x a).reps.map (x a).carrier) :=
  (QuarticProjection.Cyclic.transversal (Γ := Γ)
    (n := fun a => (x a).n) (S := fun a => (x a).child.frame.G)
    (Y := fun a => (x a).a.labels) (ρ := fun a => (x a).orbit)
    (x := fun a => (x a).a.base) (u := fun a => (x a).carrier)
    (fun a => (x a).child.problem.roots) h.parent.degree h.count
    (h.sameBlock (fun a => (x a).a.base) h.base) h.parent.roots).1

theorem align (i : ∀ a, (x a).a.labels)
    (hi : Num Γ (fun a => label (x a).a (i a))) :
    Scan.Table Γ (fun a => (x a).carrier ((x a).align (i a))) := by
  let n := fun a => (x a).reps.length
  let pred := fun a (g : (x a).child.frame.G) =>
    decide ((x a).orbit.act (x a).a.base g = i a)
  have init : Scan.Table Γ (fun a => (x a).carrier 1) := by
    apply Word.congr (Scan.Table.identity h.parent.degree)
    intro a
    exact congrArg (Codec.permutation (x a).n).put (map_one (x a).carrier).symm
  have hn : Num Γ n := h.reps.count.congr (fun _ => List.length_map _)
  have keys := Atom.Probe.entries (l := fun a => (x a).reps)
    (f := fun a => (x a).carrier) h.reps h.parent.degree
  refine GI.RAM.Quartic.Norm.findEncoded (fun a => (x a).reps) pred
    (fun a g => (Codec.permutation (x a).n).put ((x a).carrier g))
    (fun _ => 1) init hn keys ?_
  have moves := (h.liftFin n).move (fun z => (x z.1).reps.get z.2) keys
    (fun z => (x z.1).a.base) (h.base.liftFin n)
  apply (First.Quartic.LabelScheme.bit_eq_num moves (hi.liftFin n)).congr
  intro z
  simp only [pred,decide_eq_true_eq,(label_injective (x z.1).a).eq_iff]

theorem locals (l : ∀ a, List (x a).child.frame.G)
    (hl : PermList Γ (fun a => (l a).map (x a).carrier)) :
    PermList Γ (fun a => (l a).map (x a).localView) :=
  Atom.Lift.transfer (fun a => (x a).carrier) (fun a => (x a).localView)
    (fun a => (x a).child.frame.numberedDomain.faithful) (fun a => (x a).child.frame.gens)
    l (fun a => (x a).child.frame.generated) h.parent.degree h.parent.support
    h.parent.columns.gens h.parent.columns.locals hl

theorem tops (l : ∀ a, List (x a).child.frame.G)
    (hl : PermList Γ (fun a => (l a).map (x a).carrier)) :
    PermList Γ (fun a => (l a).map (x a).topView) :=
  Atom.Lift.transfer (fun a => (x a).carrier) (fun a => (x a).topView)
    (fun a => (x a).child.frame.numberedDomain.faithful) (fun a => (x a).child.frame.gens)
    l (fun a => (x a).child.frame.generated) h.parent.degree h.parent.topDegree
    h.parent.columns.gens h.parent.columns.tops hl

end Data

end GI.Quartic.Large.Linear.Jobs.Join
