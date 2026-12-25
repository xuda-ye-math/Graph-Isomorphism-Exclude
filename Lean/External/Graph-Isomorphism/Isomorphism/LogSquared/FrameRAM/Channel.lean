module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyRight
public import Isomorphism.LogSquared.FrameRAM.ImageReturn
public import GIReduce.LogSquared.Positions.TreePassiveRoundEndpointLabels

@[expose] public section

/-! # Track a surjective change of action with two ordered generator lists -/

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
open GI.RAM.ShortRead GI.Service GI.FiniteAlgebra.Dispatch

structure Channel where
  G : Type
  H : Type
  [source : Group G]
  [target : Group H]
  m : ℕ
  n : ℕ
  p : G →* Perm m
  q : H →* Perm n
  hp : Function.Injective p
  hq : Function.Injective q
  f : G →* H
  onto : Function.Surjective f
  s : Seeds G

attribute [instance] Channel.source Channel.target

namespace Channel
variable (u : Channel)

abbrev both := u.q.comp u.f
abbrev steps := Lifts.compute u.p u.q u.hp u.hq u.f u.s.entries
abbrev pick (y : u.H) := u.steps.pick y
def sectionAt (y : u.H) : u.G := if y = 1 then 1 else u.pick y

theorem section_one : u.sectionAt 1 = 1 := by simp [sectionAt]

theorem section_right : Function.RightInverse u.sectionAt u.f := by
  intro y
  rw [sectionAt]
  split
  · subst y
    exact map_one _
  apply u.steps.maps
  obtain ⟨x,rfl⟩ := u.onto y
  exact ⟨x,by rw [u.s.top]; exact Subgroup.mem_top _,rfl⟩

theorem image_top : listGroup (u.s.entries.map u.f) = ⊤ := by
  rw [listGroup_map,u.s.top,Subgroup.map_top_of_surjective _ u.onto]

abbrev seeds := Summand.Assembly.shorten u.q u.hq _ u.image_top

theorem seed_map : u.seeds.entries.map u.q = compressGenerators (u.s.entries.map u.both) := by
  rw [Summand.Assembly.compact_map,List.map_map]
  rfl

abbrev back (r : Option (GeneratorCoset u.H)) := u.steps.pullAnswer 1 r

theorem exact_back (r : Option (GeneratorCoset u.H)) :
    answers (u.back r) = u.f ⁻¹' answers r := by
  have full : RightSet (listGroup u.s.entries) 1 = Set.univ := by
    rw [u.s.top]
    exact Set.eq_univ_of_forall fun _ => Subgroup.mem_top _
  have covers : answers r ⊆ u.f '' RightSet (listGroup u.s.entries) 1 := by
    rw [full,Set.image_univ,Set.range_eq_univ.mpr u.onto]
    exact Set.subset_univ _
  refine (u.steps.pullAnswer_exact 1 r covers).trans ?_
  change _ ∩ u.f ⁻¹' answers r = _
  rw [full,Set.univ_inter]

structure Read (Γ : Formula.Context α) (u : α → Channel) : Prop where
  m : Num Γ (fun i => (u i).m)
  n : Num Γ (fun i => (u i).n)
  src : PermList Γ (fun i => (u i).s.entries.map (u i).p)
  dst : PermList Γ (fun i => (u i).s.entries.map (u i).both)
end Channel

end Node

end GI.LogSquared.FrameRAM
end
