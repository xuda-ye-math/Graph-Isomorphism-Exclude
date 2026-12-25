module

public import GIReduce.LogSquared.Positions.ChartBatch

@[expose] public section

/-!
# The relaxed test includes empty light batches and every exact transporter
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

abbrev span (x : V) (B : Finset X) := R.orbitSpan (D.lifted.complement B) x

def source (x : V) (B : Finset (Light A w u)) : span D R x (region B) :=
  ⟨x,R.source_mem _ x⟩

abbrev Choices (x : V) :=
  ∀ B : Finset (Light A w u), R.Corrections (batch D B) (span D R x (region B))

variable (x y : V) (E : Choices D R x)

def algebra (r : ℕ) (B : Finset (Light A w u)) :=
  Entry.extra (E B) (heavy D (batch D B).subtype (names D B)) (light D (batch D B).subtype) r

def relaxed (r : ℕ) : Set D.lifted.ambient :=
  {z | ∀ B : Finset (Light A w u), B.card ≤ limit r (level u) →
    R.entry (algebra D R x E r B) (source D R x B)
      (span D R y ((subsets D.lifted.action).act (region B) z)) y z}

theorem contains {z : D.lifted.ambient} (h : ∃ c : Cˣ, R.move z c x = y) :
    z ∈ relaxed D R x y E r := by
  intro B _
  apply R.entry_exact _ (D.lifted.complement (region B)) _ _ rfl _ _
    (D.lifted.carry (region B) z) _ h
  intro k hk
  have hm := D.lifted.carry _ z⁻¹ k hk
  rwa [inv_inv,RightAction.act_inv] at hm

end Chart

end Mixed
end GI.LogSquared.Positions
end

