module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Diagonal
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.First
public import Isomorphism.First.Alternative.Short.Pullback.Pick

@[expose] public section

/-!
# Selecting the exact lift of a projected entry

A matching top element determines the target column in every row.
That cell is nonempty, so the ordinary wire parser supplies a coset
with no default. Its generators and representative are displayed in
the parent cover and in the old top before lifting.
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

variable (q : Query) (z : q.Top) (i : q.a.labels)

abbrev topFits := z ∈ Matches q.topBlocks (q.child.problem.projectEntries q.a.system q.a.cells)
abbrev target := q.topBlocks.act i z
abbrev selected := q.entries i (q.target z i)
abbrev picked := q.child.problem.projectPick q.a.system q.a.cells z i
abbrev lifts := q.child.problem.projectLifts (q.selected z i).generators
abbrev kernel := q.child.problem.projectKernel (q.a.cells i (q.target z i))

variable (valid : q.a.gate) (hz : q.topFits z)
include valid hz

theorem present : q.saved i (q.target z i) = some (q.selected z i) := by
  have ha := (q.child.problem.projectPick_mem q.a.system q.a.cells valid.1 hz i).1
  unfold selected entries
  cases e : q.saved i (q.target z i) with
  | none =>
    change q.picked z i ∈ GI.FiniteAlgebra.Transport.answers (q.saved i (q.target z i)) at ha
    rw [e] at ha
    contradiction
  | some c => rfl

theorem pick_eq : q.picked z i = (q.lifts z i).representative (q.selected z i).rep (q.old z) := by
  unfold picked GI.Vector.Homogeneous.Relative.projectPick GI.Vector.Homogeneous.Relative.projectCellPick
  have he := q.present z i valid hz
  dsimp only [saved,target,topBlocks] at he
  rw [he]

theorem kernel_eq : q.kernel z i = q.child.frame.domain.reduce (q.lifts z i).kernel := by
  unfold kernel GI.Vector.Homogeneous.Relative.projectKernel
  have he := q.present z i valid hz
  dsimp only [saved] at he
  rw [he]

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

variable (z : ∀ a, (x a).Top) (hz : Scan.Table Γ (fun a => (z a).val))
    (i : ∀ a, (x a).a.labels) (hi : Num Γ (fun a => label (x a).a (i a)))

include hz hi

theorem selected :
    PermList Γ (fun a => ((x a).selected (z a) (i a)).generators.map (x a).carrier) ∧
    Scan.Table Γ (fun a => (x a).carrier ((x a).selected (z a) (i a)).rep) := by
  let u := fun a => (x a).carrier
  let l := fun a => (x a).saved (i a) ((x a).target (z a) (i a))
  have hs := h.cell i hi (fun a => (x a).target (z a) (i a)) (h.next z hz i hi)
  exact Pullback.parts u (fun a => (x a).selected (z a) (i a)) h.parent.degree
    (Pullback.content u l h.parent.degree hs)

theorem representative : Scan.Table Γ (fun a => (x a).carrier
    (((x a).lifts (z a) (i a)).representative ((x a).selected (z a) (i a)).rep ((x a).old (z a)))) := by
  let c := fun a => (x a).selected (z a) (i a)
  obtain ⟨gens,rep⟩ := h.selected z hz i hi
  exact Pullback.representative (fun a => (x a).carrier) (fun _ => MonoidHom.id _)
    (fun a => (x a).child.frame.numberedDomain.faithful) (fun _ => Function.injective_id)
    (fun a => (x a).topView) (fun a => (c a).generators) h.parent.degree h.parent.topDegree
    gens (h.tops (fun a => (c a).generators) gens) (fun a => (c a).rep) (fun a => (x a).old (z a))
    rep (h.topAt (fun a => (c a).rep) rep) (h.old z hz)

theorem kernels : PermList Γ (fun a =>
    ((x a).lifts (z a) (i a)).kernel.map (x a).carrier) := by
  let l := fun a => ((x a).selected (z a) (i a)).generators
  have gs := (h.selected z hz i hi).1
  exact Pullback.kernelList (fun a => (x a).carrier) (fun _ => MonoidHom.id _)
    (fun a => (x a).child.frame.numberedDomain.faithful) (fun _ => Function.injective_id)
    (fun a => (x a).topView) l h.parent.degree h.parent.topDegree gs (h.tops l gs)

end Data

end GI.Quartic.Large.Linear.Jobs.Join
