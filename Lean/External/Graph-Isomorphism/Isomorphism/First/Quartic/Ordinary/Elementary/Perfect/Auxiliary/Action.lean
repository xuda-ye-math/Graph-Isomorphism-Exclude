module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Raised
public import GIMachine.Quartic.Affine.Seed.Wreath

@[expose] public section

/-!
# The chart based at the orbit of the identity label

Recover the distinguished orbit from the visible label test.
For a row letter, conjugate the entry into this fixed stabilizer
by the transports to its source and destination. The image then
uses the same numbered stabilizer action as the matrix scan.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic.Focus

namespace Source

variable (u : Source)

abbrev base := u.task.orbitBase u.s.x.F u.w
abbrev Sync := u.quotientRows.group
abbrev Cover := u.task.OrbitCover u.s.x.F u.w
abbrev fullChart := u.task.orbitAction u.s.x.F u.w
abbrev π := u.task.orbitProjection u.s.x.F
abbrev dim := u.task.orbitDegree u.s.x.F u.w
abbrev blockWidth := u.localDegree u.base
abbrev rowBlocks := u.w.orbitBlocks u.s.gamma u.base u.π
abbrev transfer (i : u.Orbit) (g : u.N.G) := u.w.orbitRoute u.s.gamma u.base i g

abbrev topAction := u.quotientRows.action.toPerm

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


theorem base : Num Γ (fun i => (u i).base.val) := by
  have one : Scan.Table Γ (fun i => Jobs.cover (u i).N 1) := by
    simpa only [map_one] using Scan.Table.identity h.seed.degree
  exact h.orbits.parent _ (h.seed.index (fun _ => 1) one)

theorem actionColumn : Column Γ (fun i => (u i).projected) (fun i => (u i).topAction) :=
  ⟨h.basic.degree,h.count,h.top_gens,h.outer_map⟩

theorem transfer (i : ∀ a, (u a).Orbit) (hi : Num Γ (fun a => (i a).val))
    (g : ∀ a, (u a).N.G) (hg : Scan.Table Γ (fun a => Jobs.cover (u a).N (g a))) :
    Scan.Table Γ (fun a => (u a).embed (u a).base ((u a).transfer (i a) (g a))) := by
  have left := h.send (fun a => (u a).base) i h.base hi
  have right := h.send (fun a => (u a).base)
    (fun a => (u a).L.action.act (i a) (g a)) h.base (h.moved i hi g hg)
  apply Word.congr ((left.mul hg h.seed.degree).mul (right.inv h.seed.degree) h.seed.degree)
  intro a
  simp only [Source.transfer,GI.Vector.Affine.Job.Seed.orbitRoute,
    Source.embed,MonoidHom.comp_apply,Subgroup.subtype_apply,map_mul,map_inv]

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

theorem blockWidth : Num Γ (fun i => (u i).blockWidth) :=
  h.degree hw (fun i => (u i).base) h.base

theorem chartDegree : Num Γ (fun i => (u i).dim) :=
  h.basic.degree.add (h.count.add (h.count.mul (h.blockWidth hw)))

theorem letter (i : ∀ a, (u a).Orbit) (hi : Num Γ (fun a => (i a).val))
    (g : ∀ a, (u a).N.G) (hg : Scan.Table Γ (fun a => Jobs.cover (u a).N (g a))) :
    Scan.Table Γ (fun a => (u a).perm (u a).base ((u a).transfer (i a) (g a))) :=
  h.perm hw (fun a => (u a).base) h.base _ (h.transfer i hi g hg)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

