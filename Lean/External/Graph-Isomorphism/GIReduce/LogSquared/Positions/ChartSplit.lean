module

public import GIReduce.LogSquared.Positions.ChartProject

@[expose] public section

/-!
# Every candidate splits, with the original coset retained as a constraint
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

variable {r : ℕ} (B J : Short A w u r)

structure Split (q : GeneratorCoset S) : Prop where
  moves : ∀ g ∈ q.solutions, (permute D η r).act B g = J
  factors : ∀ g ∈ q.solutions, ∃ v : remainder D η B, ∃ m : batch D B.val,
    v.val.val * m.val * η q.rep = η g

include fixedNames in
theorem split_branch [Finite S] (s : List S) (hs : listGroup s = ⊤)
    {q : GeneratorCoset S} (hq : q ∈ sections D η B J s) : Split D η B J q := by
  obtain ⟨he,hk,_⟩ := branch_spec D η B J s hs hq
  have hf (g : S) (hg : g ∈ q.solutions) :
      ∃ l ∈ (watch D η B).ker, l.val*q.rep = g := by
    change g*q.rep⁻¹ ∈ listGroup q.generators at hg
    rw [hk] at hg
    obtain ⟨l,hl,ha⟩ := hg
    exact ⟨l,hl,eq_mul_inv_iff_mul_eq.mp ha⟩
  constructor
  · intro g hg
    obtain ⟨l,_,rfl⟩ := hf g hg
    rw [RightAction.act_mul,show (permute D η r).act B l.val = B from l.property,he]
  intro g hg
  obtain ⟨l,hl,rfl⟩ := hf g hg
  obtain ⟨v,m,hm⟩ := split D η fixedNames B l hl
  exact ⟨v,m,by rw [hm,map_mul]⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

