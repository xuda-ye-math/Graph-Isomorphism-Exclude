module

public import Isomorphism.LogSquared.FrameRAM.SummandRead
public import GITheory.Bound.Layers.Orbit
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-! # Regular factor tables with a retained lift for every entry -/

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
namespace Plan
variable (p : Plan) (i : p.I)

theorem covers : Function.Surjective (p.projection i) :=
  (coord_onto p.T i).comp p.onto

theorem finite : Finite (p.T i) := by
  have : Finite (∀ j, p.T j) := p.bounded.1
  exact Finite.of_surjective _ (coord_onto p.T i)

def regular : RightAction p.v.G (p.T i) where
  act x g := x * p.projection i g
  act_one x := by simp
  act_mul x g h := by simp [mul_assoc]

theorem move (g : p.v.G) : (p.regular i).act 1 g = p.projection i g :=
  one_mul _

local instance fin : Fintype (p.T i) := @Fintype.ofFinite _ (p.finite i)

def lifts : List p.v.G := Sift.orbitReps (p.regular i) 1 p.s

def table : CoverTable (p.T i) where
  rows := (p.lifts i).map (p.projection i)
  all x := by
    obtain ⟨g,rfl⟩ := p.covers i x
    have h : g ∈ listGroup p.s := p.full.symm ▸ mem_top _
    obtain ⟨a,ha,he⟩ := Sift.orbitReps_complete (p.regular i) 1 p.s h
    exact List.mem_map.mpr ⟨a,ha,by rwa [move,move] at he⟩
  unique := by
    have he : ⇑(p.projection i) = (p.regular i).act 1 := funext fun g => (p.move i g).symm
    rw [he]
    exact Sift.stages_nodup _ _ _ _

theorem card : (p.lifts i).length = Nat.card (p.T i) :=
  (List.length_map (f := p.projection i) (as := p.lifts i)).symm.trans (p.table i).length

theorem saturates {c : ℕ} (h : Nat.card (p.T i) ≤ c) :
    Sift.stages (p.regular i) 1 p.s c = p.lifts i :=
  Sift.stages_eq_orbitReps _ _ _ ((p.card i).le.trans h)

theorem compares (k : Fin p.length) (x y : p.v.G) :
    p.v.act x * (p.v.act y)⁻¹ ∈ listGroup ((p.kernel k).map p.v.act) ↔
      (p.regular (p.index k)).act 1 x = (p.regular (p.index k)).act 1 y := by
  rw [← map_inv,← map_mul,listGroup_map,mem_map_iff_mem p.v.faithful,p.generated,
    MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one,move,move]

end Plan

end Summand

end Node

end GI.LogSquared.FrameRAM
end
