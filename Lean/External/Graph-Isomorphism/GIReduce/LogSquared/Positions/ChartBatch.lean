module

public import GIReduce.LogSquared.Positions.ChartCorrect
public import GITheory.Position.Batches.Mixed.Action

@[expose] public section

/-!
# The batch fixing heavy names and its retained complement
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

def region (B : Finset (Light A w u)) : Finset X :=
  Finset.univ.filter fun x => ∀ h : w (A.color x) < Nat.clog 2 (u+2), (⟨x,h⟩ : Light A w u) ∈ B

def batch (B : Finset (Light A w u)) : Subgroup D.lifted.ambient :=
  D.lifted.batch (region B) ⊓ ⨅ x : Heavy A w u, WreathAction.fixed D.lifted.action x.val

theorem names (B : Finset (Light A w u)) (g : batch D B) (x : Heavy A w u) :
    ((batch D B).subtype g).val.outer x.val = x.val :=
  (Subgroup.mem_iInf.mp g.property.2) x

include fixedNames in
theorem supported (P : Subgroup S) (g : S) (hg : g ∈ P) :
    η g ∈ batch D ((slots (light D η)).support P) := by
  refine ⟨(within_iff _ _ _).mpr ?_,Subgroup.mem_iInf.mpr (fun x => fixedNames g x)⟩
  intro x hx
  by_contra h
  apply hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hl => ?_⟩
  apply (support_iff _).mpr
  refine ⟨g,hg,?_⟩
  apply not_and_or.mp
  intro he
  exact h ⟨congrArg Subtype.val he.1,he.2⟩

theorem commute (hc : D.lifted.LocalCommutes R) (B : Finset (Light A w u)) :
    R.Commutes (D.lifted.complement (region B)) (batch D B) :=
  fun g hg => D.lifted.commutes R (region B) hc g hg.1

end Chart

end Mixed
end GI.LogSquared.Positions
end

