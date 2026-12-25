module

public import Isomorphism.LogSquared.FrameRAM.SummandCutMember
public import Isomorphism.LogSquared.FrameRAM.ProfileTurn
public import GIReduce.LogSquared.Positions.TreePassiveRoundRetainedSeeds

@[expose] public section

/-! # A single charged coset scan for both the transversal and retained generators -/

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
variable (s : Division) (c : ℕ)

abbrev tails := keepTails s.q s.P s.cut s.table s.v.seeds c
abbrev gens := keepGens s.q s.P s.cut s.table s.v.panelDomain s.v.seeds c
abbrev seeds (bound : s.group.index ≤ c) :=
  let _ : Finite s.v.H := Finite.of_injective _ s.v.faithful
  keepSeeds s.q s.P s.cut s.table s.v.panelDomain s.v.seeds s.v.seed_top c bound

theorem full (bound : s.group.index ≤ c) : listGroup (s.seeds c bound) = ⊤ :=
  let _ : Finite s.v.H := Finite.of_injective _ s.v.faithful
  keepSeeds_top s.q s.P s.cut s.table s.v.panelDomain s.v.seeds s.v.seed_top c bound

abbrev act := s.v.act.comp s.group.subtype
theorem seed_map (bound : s.group.index ≤ c) :
    (s.seeds c bound).map s.act = (s.gens c).map s.v.act := by
  have e : (s.seeds c bound).map s.group.subtype = s.gens c := by
    let _ : Finite s.v.H := Finite.of_injective _ s.v.faithful
    dsimp only [seeds,keepSeeds,asMembers]
    rw [List.map_map]
    exact (List.attach_map_val (l := s.gens c) (f := id)).trans (List.map_id _)
  exact (List.map_map (f := s.group.subtype) (g := s.v.act)).symm.trans
    (congrArg (List.map s.v.act) e)

namespace Read
variable {s : α → Division} {main : CFSG} (h : Read Γ main s)
include h

variable (z : Data Γ (fun i => (s i).v)) {c : α → ℕ} (hc : Num Γ c)
    (bound : ∀ i, (s i).group.index ≤ c i)
include z hc bound

theorem tails : PermList Γ (fun i => ((s i).tails (c i)).map (s i).v.act) := by
  let _ : ∀ i, Finite (s i).v.H := fun i => Finite.of_injective _ (s i).v.faithful
  exact Solvable.Selection.tails_word (fun i => (s i).group) (fun i => (s i).v.act)
    (fun i => (s i).v.seeds)
    (fun i => subgroupTest (s i).P (s i).table (s i).q (s i).cut)
    (fun i => subgroupTest_ok (s i).P (s i).table (s i).q (s i).cut)
    z.degree hc z.seeds bound h.matchesGroup

theorem gens : PermList Γ (fun i => ((s i).gens (c i)).map (s i).v.act) := by
  let _ : ∀ i, Finite (s i).v.H := fun i => Finite.of_injective _ (s i).v.faithful
  have f := Solvable.Selection.small_word (fun i => (s i).group) (fun i => (s i).v.act)
    (fun i => (s i).v.seeds)
    (fun i => subgroupTest (s i).P (s i).table (s i).q (s i).cut)
    (fun i => subgroupTest_ok (s i).P (s i).table (s i).q (s i).cut)
    z.degree hc z.seeds bound h.matchesGroup
  apply Word.congr (f.compressed h.degree)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (s i).v.panelDomain (s i).v.act (s i).v.faithful _).symm

theorem seeds : PermList Γ (fun i => ((s i).seeds (c i) (bound i)).map (s i).act) := by
  apply Word.congr (h.gens z hc bound)
  intro i
  exact congrArg (Codec.permutation _).list.put ((s i).seed_map _ _).symm

end Read
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
