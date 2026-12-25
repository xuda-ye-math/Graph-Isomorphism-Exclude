module

public import Isomorphism.LogSquared.FrameRAM.SummandCutRelations

@[expose] public section

/-! # Enumerate a subgroup image with witnesses, using only a kernel membership test -/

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
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Fibre
structure Task where
  G : Type
  [group : Group G]
  n : ℕ
  f : G →* Perm n
  inj : Function.Injective f
  H : Subgroup G
  Q : Type
  [quotient : Group Q]
  π : G →* Q
  l : List G
  gen : listGroup l = H

attribute [instance] Task.group Task.quotient

namespace Task
variable (w : Task)

abbrev target := w.H.map w.π
abbrev map : w.H →* w.target := w.π.subgroupMap w.H
abbrev u := w.f.comp w.H.subtype
abbrev roots := asMembers w.H w.l w.gen

theorem full : listGroup w.roots = ⊤ := asMembers_generated _ _ _

theorem seedRows : w.roots.map w.u = w.l.map w.f := by
  have he : w.roots.map w.H.subtype = w.l := by
    rw [roots,asMembers,List.map_map]
    exact (List.attach_map_val (l := w.l) (f := id)).trans (List.map_id _)
  exact (List.map_map (f := w.H.subtype) (g := w.f)).symm.trans (congrArg (List.map w.f) he)

instance finite : Finite w.G := Finite.of_injective w.f w.inj
instance alphabet : Fintype w.target := by
  have := Finite.of_surjective w.map (w.π.subgroupMap_surjective w.H)
  exact Fintype.ofFinite _

def move : RightAction w.H w.target where
  act x g := x * w.map g
  act_one x := by simp
  act_mul x g h := by simp [mul_assoc]

theorem one (g : w.H) : w.move.act 1 g = w.map g := one_mul _

abbrev lifts := Sift.orbitReps w.move 1 w.roots

def display : ModelPlay.Presentation :=
  ⟨w.target,inferInstance,inferInstance,
    { rows := w.lifts.map w.map
      all x := by
        obtain ⟨g,rfl⟩ := w.π.subgroupMap_surjective w.H x
        have h : g ∈ listGroup w.roots := w.full.symm ▸ mem_top _
        obtain ⟨a,ha,he⟩ := Sift.orbitReps_complete w.move 1 w.roots h
        exact List.mem_map.mpr ⟨a,ha,by rwa [one,one] at he⟩
      unique := by
        have he : ⇑w.map = w.move.act 1 := funext fun g => (w.one g).symm
        rw [he]
        exact Sift.stages_nodup _ _ _ _ }⟩

theorem card : w.lifts.length = Nat.card w.target :=
  (List.length_map (f := w.map) (as := w.lifts)).symm.trans w.display.table.length

theorem saturated {c : ℕ} (h : Nat.card w.target ≤ c) :
    Sift.stages w.move 1 w.roots c = w.lifts :=
  Sift.stages_eq_orbitReps _ _ _ (w.card.le.trans h)

theorem equal (l : List w.G) (e : listGroup l = w.π.ker) (x y : w.H) :
    w.u x * (w.u y)⁻¹ ∈ listGroup (l.map w.f) ↔ w.move.act 1 x = w.move.act 1 y := by
  change w.f x.val * (w.f y.val)⁻¹ ∈ _ ↔ _
  rw [← map_inv,← map_mul,listGroup_map,mem_map_iff_mem w.inj,e,MonoidHom.mem_ker,
    map_mul,map_inv,mul_inv_eq_one,one,one]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end Task
end Fibre

end Summand

end Node

end GI.LogSquared.FrameRAM
end
