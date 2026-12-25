module

public import GIReduce.LogSquared.Positions.ChartAlign

@[expose] public section

/-!
# The exact span alignment condition on each shifted branch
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

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)

abbrev targetSpace := span D R y ((subsets D.lifted.action).act (region J.val) z)

def target : targetSpace D R y z J := ⟨y,R.source_mem _ y⟩

def aligners : Set (batch D B.val) :=
  {m | R.aligns (spaceAt D R x B) (targetSpace D R y z J) (m.val * η q.rep * z)}

structure Pivot where
  m : batch D B.val
  d : Cˣ
  carries : (spaceAt D R x B).map (R.move (m.val * η q.rep * z) d).toLinearMap =
    targetSpace D R y z J

theorem pivot_iff :
    Nonempty (Pivot D η R x y z B J q) ↔ (aligners D η R x y z B J q).Nonempty := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.m,a.d,a.carries⟩
  rintro ⟨m,d,hd⟩
  exact ⟨⟨m,d,hd⟩⟩

theorem required (hs : Split D η B J q) (g : S) (hg : g ∈ q.solutions)
    (he : g ∈ grid D η R x y E z r B J) : (aligners D η R x y z B J q).Nonempty := by
  obtain ⟨v,m,hm⟩ := hs.factors g hg
  have ha := he.2
  rw [← hm,mul_assoc v.val.val m.val, mul_assoc v.val.val] at ha
  obtain ⟨a,_,hh,_⟩ := ha
  exact ⟨m,R.strip_first (x := source D R x B.val) rfl v.val _ ⟨a,hh⟩⟩

theorem reject (hs : Split D η B J q) (hn : aligners D η R x y z B J q = ∅) :
    q.solutions ∩ grid D η R x y E z r B J = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun g hg =>
    (required D η R x y E z B J q hs g hg.1 hg.2).ne_empty hn

end Chart

end Mixed
end GI.LogSquared.Positions
end

