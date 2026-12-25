module

public import Isomorphism.LogSquared.FrameRAM.SummandDeck
public import Isomorphism.LogSquared.FrameRAM.SummandCap
public import GIReduce.LogSquared.Positions.TreePassiveRoundSurvivors
public import Isomorphism.LogSquared.MatchRAM.Scan

@[expose] public section

/-! # Select the large factors using the tables in cursor order -/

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
open GI.RadicalFree

structure Division where
  v : Node
  hs : Group.IsSolvable v.passiveImage
  gap : v.StrictInput
  P : ∀ M : minima (MatrixImage.residual v), Power M
  [finite : Fintype (minima (MatrixImage.residual v))]

attribute [instance] Division.finite

namespace Division
variable (s : Division)
def start (v : Node) (hs : Group.IsSolvable v.passiveImage) (gap : v.StrictInput) :
    Division := by
  let _ := Finite.of_injective _ v.faithful
  let _ := Fintype.ofFinite (minima (MatrixImage.residual v))
  exact ⟨v,hs,gap,Classical.choice (MatrixImage.free v hs gap).powers⟩

abbrev q := MatrixImage.q s.v
abbrev plan := Layer.plan s.v s.hs s.gap s.P
abbrev sites := s.plan.sites
abbrev table (j : Index s.P) : CoverTable (simpleType s.P j) := s.plan.table j
abbrev cut := discarded s.P s.table 512 s.v.z.r
abbrev live := Survivors s.P s.table 512 s.v.z.r
abbrev group := retained s.q s.P s.cut
abbrev base := Layer.base s.v s.P

theorem small (j : Index s.P) : Nat.card (simpleType s.P j) ≤ 2^(s.v.z.r^2) :=
  Layer.cap s.v s.hs s.gap s.P j

theorem kept (x : s.v.H) : x ∈ s.group ↔ x ∈ s.base ∧
    ∀ i : Index s.P, i ∈ s.cut → x ∈ (listGroup (s.plan.ideal i)).map s.base.subtype := by
  constructor
  · intro hx
    have hu := retained_le s.q s.P s.cut hx
    have he := (retained_iff s.q s.P s.cut hu).mp hx
    refine ⟨hu,fun i hi => ⟨⟨x,hu⟩,?_,rfl⟩⟩
    exact (s.plan.ideal_eq i).ge (congrFun he ⟨i,hi⟩)
  rintro ⟨hu,hm⟩
  apply (retained_iff s.q s.P s.cut hu).mpr
  funext i
  obtain ⟨y,hy,hx⟩ := hm i.val i.property
  have eq : y = (⟨x,hu⟩ : s.base) := Subtype.ext hx
  subst y
  exact (s.plan.ideal_eq i.val).le hy

end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
