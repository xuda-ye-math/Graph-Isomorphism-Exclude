module

public import Isomorphism.LogSquared.FrameRAM.SummandCutRead

@[expose] public section

/-! # Test subgroup membership on the incoming numbered action -/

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
open GI.RadicalFree GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Division
variable (s : Division)
theorem restricted_action :
    s.plan.v.act = s.v.act.comp s.base.subtype :=
  congrArg (fun f : s.v.H →* Perm s.v.degree => f.comp s.base.subtype)
    (Pullback.numbered_act _ _)

theorem roots : listGroup s.plan.s = ⊤ := s.plan.full

theorem membership (l : List s.plan.v.G) (x : s.v.H) :
    s.v.act x ∈ listGroup (l.map s.plan.v.act) ↔ x ∈ (listGroup l).map s.base.subtype := by
  have he : listGroup (l.map s.plan.v.act) = ((listGroup l).map s.base.subtype).map s.v.act := by
    rw [listGroup_map]
    exact (congrArg (fun f => (listGroup l).map f) s.restricted_action).trans
      (Subgroup.map_map (listGroup l) s.v.act s.base.subtype).symm
  rw [he]
  exact mem_map_iff_mem s.v.faithful

theorem atBase (x : s.v.H) :
    s.v.act x ∈ listGroup (s.plan.s.map s.plan.v.act) ↔ x ∈ s.base := by
  rw [membership,s.roots]
  constructor
  · rintro ⟨y,_,rfl⟩
    exact y.property
  exact fun h => ⟨⟨x,h⟩,mem_top _,rfl⟩

namespace Read
variable {s : α → Division} {main : CFSG} (h : Read Γ main s)
include h

variable (x : ∀ i, (s i).v.H) (hx : Scan.Table Γ (fun i => (s i).v.act (x i)))
include hx

theorem atBase : Num Γ (fun i => bit (x i ∈ (s i).base)) := by
  let _ := Clock.short main
  have ht := PermList.member h.inputs.roots hx h.degree
  exact ht.congr fun i => congrArg bit (propext ((s i).atBase (x i)))

theorem projected (j : ∀ i, Index (s i).P)
    (hj : Num Γ (fun i => Roster.rank (s i).sites (j i))) :
    Num Γ (fun i => bit (x i ∈ (listGroup ((s i).plan.ideal (j i))).map (s i).base.subtype)) :=
  (PermList.member (h.access j hj).kernel hx h.degree).congr fun i =>
    congrArg bit (propext ((s i).membership _ _))

end Read
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
