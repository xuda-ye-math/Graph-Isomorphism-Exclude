module

public import Isomorphism.LogSquared.FrameRAM.SummandCutRoster
public import Isomorphism.LogSquared.FrameRAM.SummandDerived

@[expose] public section

/-! # Read the radical and pure generating lists in the retained action -/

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
abbrev view := (MatrixImage.view s.v).restrict s.group
theorem displayed : s.view.act = s.act :=
  congrArg (fun f : s.v.H →* Perm s.v.degree => f.comp s.group.subtype)
    (Pullback.numbered_act _ _)

theorem pure_map (j : s.live) :
    (s.pure j).map s.act = (s.plan.axis j.val).map s.plan.v.act := by
  have h := GI.Service.liftList_map s.group (s.raw j) (s.inside j)
  calc
    _ = ((s.pure j).map s.group.subtype).map s.v.act :=
      (List.map_map (g := s.v.act) (f := s.group.subtype)).symm
    _ = (s.raw j).map s.v.act := congrArg (List.map s.v.act) h
    _ = _ := (List.map_map (f := s.base.subtype) (g := s.v.act)).trans
      (congrArg (fun u : s.base →* Perm s.v.degree => (s.plan.axis j.val).map u)
        s.restricted_action.symm)

theorem radical_map :
    s.radicalRows.map s.act = (MatrixImage.generators s.v).map s.v.act := by
  apply (List.map_map (f := s.group.subtype) (g := s.v.act)).symm.trans
  exact congrArg (List.map s.v.act) (GI.Service.liftList_map _ _ _)

namespace Read
variable {s : α → Division} {main : CFSG} (h : Read Γ main s)
include h

theorem pure (j : ∀ i, (s i).live)
    (hj : Num Γ (fun i => Roster.rank (s i).order (j i))) :
    PermList Γ (fun i => ((s i).pure (j i)).map (s i).act) := by
  apply Word.congr (Inputs.axis h.inputs (fun i => (j i).val) (h.original j hj))
  intro i
  exact congrArg (Codec.permutation _).list.put ((s i).pure_map (j i)).symm

theorem radical : PermList Γ (fun i => (s i).radicalRows.map (s i).act) := by
  let _ := Clock.short main
  apply Word.congr h.inputs.ker
  intro i
  let u := s i
  apply congrArg (Codec.permutation u.v.degree).list.put
  have eq := GI.Service.liftList_map _ _ (Layer.included u.v u.P)
  exact (congrArg (fun f : u.base →* Perm u.v.degree => u.plan.t.map f)
    u.restricted_action).trans ((List.map_map (f := u.base.subtype) (g := u.v.act)).symm.trans
      ((congrArg (List.map u.v.act) eq).trans u.radical_map.symm))

end Read
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
