module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyJoint

@[expose] public section

/-! # The two blocks of every generator have the same position in the list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.Service
attribute [local instance] jointDefect_normal
variable (a : Assembly)

abbrev firstColumn (j : a.s.live) (g : a.T j) :=
  a.joined (a.lift j g,(Pi.mulSingle j g,1))

abbrev secondColumn (g : a.s.π.ker) := a.joined (g.val,(1,g))
abbrev thirdColumn (g : a.s.group) := a.joined (g,1)

theorem flatten {I B R Y : Type} [Group B] [Fintype I] [DecidableEq I] [Group R]
    {T : I → Type} [∀ i, Group (T i)] (u : List I) (l : ∀ j, List (T j))
    (r : List R) (d : List B) (v : ∀ i, T i → B) (b : R → B)
    (f : B × ((∀ i, T i) × R) → Y) :
    (coverRows (joinRows u (fun j => (l j).map (fun x => (v j x,x)))
      (r.map (fun x => (b x,x)))) d).map f =
    (u.flatMap (fun j => (l j).map (fun x => f (v j x,(Pi.mulSingle j x,1))))) ++
      r.map (fun x => f (b x,(1,x))) ++ d.map (fun x => f (x,1)) := by
  simp only [coverRows,joinRows,List.map_append,List.map_flatMap,List.map_map,Function.comp_def]
  rfl

theorem columns :
    a.raw.map a.joined =
    (a.s.order.rows.flatMap fun j => (a.order.labels j).rows.map (a.firstColumn j)) ++
      a.radical.map a.secondColumn ++ a.defect.map a.thirdColumn :=
  flatten (T := fun j => ↥(a.T j)) a.s.order.rows (fun j => (a.order.labels j).rows)
    a.radical a.defect a.lift Subtype.val a.joined

theorem mapLift {B Y : Type} [Group B] (H : Subgroup B) (s : List B) (hs : listGroup s = H)
    (f : B → Y) : (fullList H s hs).map (fun x => f x.val) = s.map f :=
  (List.map_map (g := f) (f := H.subtype)).symm.trans
    (congrArg (List.map f) (liftList_map H s hs.le))

theorem seedMap : a.seeds.map a.act = a.raw.map a.joined :=
  mapLift a.B a.raw a.generate a.joined

theorem radicalMap : a.radical.map a.radial = a.s.radicalRows.map a.s.act :=
  mapLift a.s.π.ker a.s.radicalRows a.s.radical_correct a.s.act
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
