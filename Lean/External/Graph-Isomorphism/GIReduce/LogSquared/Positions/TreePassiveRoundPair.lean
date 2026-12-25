module

public import GIReduce.LogSquared.Positions.TreePassiveRoundAxes
public import GITheory.LogSquared.Positions.DefectMatrix

@[expose] public section

/-!
# Realize the paired position as an equalizer on the actual matrix cover
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
variable {T : Type} [Group T] {p w : ℕ}

structure Paired (T : Type) [Group T] (p w : ℕ) where
  H : Type
  [group : Group H]
  [eq : DecidableEq H]
  elements : CoverTable H
  q : H →* T
  onto : Surjective q
  central : q.ker ≤ center H
  model : NaturalCover T p w

attribute [instance] Paired.group Paired.eq

variable (D : Paired T p w)

def Paired.position : Subgroup (D.H × D.model.cover.G) where
  carrier := {x | D.q x.1 = D.model.cover.project x.2}
  one_mem' := by change D.q 1 = D.model.cover.project 1; rw [map_one,map_one]
  mul_mem' := by
    intro x y hx hy
    change D.q (x.1*y.1) = D.model.cover.project (x.2*y.2)
    rw [map_mul,map_mul,show D.q x.1 = _ from hx,show D.q y.1 = _ from hy]
  inv_mem' := by
    intro x hx
    change D.q x.1⁻¹ = D.model.cover.project x.2⁻¹
    rw [map_inv,map_inv,show D.q x.1 = _ from hx]

def Paired.first := (MonoidHom.fst _ _).comp D.position.subtype
def Paired.second := (MonoidHom.snd _ _).comp D.position.subtype
def Paired.simple := D.q.comp D.first

theorem Paired.agree (x : D.position) :
    D.simple x = D.model.cover.project (D.second x) := x.property

theorem Paired.first_onto : Surjective D.first := by
  intro x
  obtain ⟨y,hy⟩ := D.model.cover.onto (D.q x)
  exact ⟨⟨(x,y),hy.symm⟩,rfl⟩

theorem Paired.second_onto : Surjective D.second := by
  intro y
  obtain ⟨x,hx⟩ := D.onto (D.model.cover.project y)
  exact ⟨⟨(x,y),hx⟩,rfl⟩

theorem Paired.simple_onto : Surjective D.simple := D.onto.comp D.first_onto

end Passive

end Mixed
end GI.LogSquared.Positions
end

