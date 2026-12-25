module

public import Isomorphism.LogSquared.MarkedRAM.Single
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Selected

@[expose] public section

/-!
# The ordered synchronized generators

Keep the simultaneous generators before all supported ones. For
each orbit in increasing order, the latter are exactly the kernel
generators embedded at that row. No deduplication is performed.
-/

noncomputable section

set_option autoImplicit false

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide

open GI.FiniteAlgebra.Transport
open Rows.Panel (atIndex index_value collect)

namespace Source

variable (u : Source)

abbrev membersOfKernel := asMembers u.Fiber u.s.gamma rfl
abbrev synchronized := u.w.orbitGenerators u.s.gamma u.π
abbrev basis : List u.Cover := u.synchronized.map u.fullChart.rangeRestrict

theorem kernel_map :
    u.membersOfKernel.map u.inclusion = u.s.gamma.map (Jobs.cover u.N) := by
  dsimp only [membersOfKernel,asMembers]
  rw [List.map_map]
  exact List.attach_map_val (l := u.s.gamma) (f := Jobs.cover u.N)

theorem chart_map : u.basis.map u.Cover.subtype =
    u.synchronized.map u.fullChart := by
  dsimp only [basis]
  rw [List.map_map]
  rfl

theorem sync_eq : u.synchronized.map u.fullChart =
    (u.N.gens.map u.quotientRows.together).map u.fullChart ++
    (u.quotientRows.insertAll (List.finRange _) (fun _ => u.membersOfKernel)).map u.fullChart :=
  List.map_append

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem fiberGens : PermList Γ (fun i => (u i).membersOfKernel.map (u i).inclusion) :=
  Word.congr h.seen.basic.gamma fun i => congrArg (Codec.permutation _).list.put (u i).kernel_map.symm

variable (hw : Scale Γ u)
include hw

theorem insertAll (l : ∀ i, (u i).Orbit → List (u i).Fiber)
    (hl : PermList (Γ.bindFin (fun i => (List.finRange (u i).L.count).length))
      (fun j => (l j.1 (atIndex j.2)).map (u j.1).inclusion)) :
    PermList Γ (fun i => ((u i).quotientRows.insertAll (List.finRange _) (l i)).map
      (u i).fullChart) := by
  let n := fun i => (u i).L.count
  let k := fun i => (List.finRange (n i)).length
  let row := fun i r => ((l i r).map ((u i).quotientRows.single r)).map (u i).fullChart
  have one := (h.liftFin k).single_list (hw.liftFin k) (fun j => atIndex j.2)
    (index_value n) (fun j => l j.1 (atIndex j.2)) hl
  apply Word.congr (collect row h.seen.count one)
  intro i
  dsimp only [GI.Abelian.Types.Projection.Rows.insertAll]
  erw [List.map_flatMap]

theorem synchronized : PermList Γ (fun i => (u i).synchronized.map (u i).fullChart) := by
  have first := h.together_list hw (fun i => (u i).N.gens) h.seen.seed.perms
  have rest := h.insertAll hw (fun i _ => (u i).membersOfKernel)
    (h.liftFin (fun i => (List.finRange (u i).L.count).length)).fiberGens
  exact Word.congr (first.append rest) fun i =>
    congrArg (Codec.permutation _).list.put (u i).sync_eq.symm

theorem chart_columns :
    PermList Γ (fun i => (u i).basis.map (u i).Cover.subtype) :=
  Word.congr (h.synchronized hw) fun i =>
    congrArg (Codec.permutation _).list.put (u i).chart_map.symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart
end
