module

public import GIReduce.LogSquared.Positions.BlockCheck
public import GIReduce.Position.Batches.Conjunction

@[expose] public section

/-!
# Intersect the saved answers once per quotient value
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F H I : Type} [Field F] [Group H] (D : Centers F H I)
    [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] (s : List H)
variable (P : Shape I)
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (l : List I) {L X : Type} [Group L] (π : L →* H)
    (ρ : RightAction L X) (x y : I → X)

variable (M : Table I H L) (hs : ∀ g, g ∈ s) (hl : ∀ i, i ∈ l)
    (hm : Exact D s P l π ρ x y M)

open Coupling
variable (hp : Parameters D P π ρ x y) (ks : List L) (τ : H → L)
    (hk : listGroup ks = π.ker) (hτ : Function.RightInverse τ π)
    (f : ∀ q : Pair L, q.Reply)

def hits : Set L := {g | ∀ i, ρ.act (x i) g = y (D.W.act i (π g))}

omit [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] in
theorem hits_closed : TernaryClosed (hits D π ρ x y) := by
  intro g h r hg hh hr i
  have ha := hh (D.W.act (D.W.act i (π g)) (π h)⁻¹)
  rw [D.W.inv_act] at ha
  rw [ρ.act_mul,ρ.act_mul,hg i,← ha,ρ.act_inv,map_mul,map_mul,map_inv,
    D.W.act_mul,D.W.act_mul]
  exact hr _

def branch (u : H) :=
  Coupling.combine (some ⟨ks,τ u⟩) (l.flatMap (test D P M u))

theorem branch_count (u : H) :
    ((branch D P l M ks τ u).requests f).length ≤ l.length := by
  refine (combine_count f _ _).trans ?_
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_comm]
    exact Nat.add_le_add ih (by unfold test; dsimp; split <;> simp; split <;> simp)

include hs hl hm hp hk hτ in
theorem branch_iff (u : H) (g : L) :
    g ∈ answers ((branch D P l M ks τ u).run f) ↔ π g = u ∧ g ∈ hits D π ρ x y := by
  rw [branch,combine_iff]
  change g ∈ RightSet (listGroup ks) (τ u) ∧ _ ↔ _
  rw [mem_rightSet,hk,MonoidHom.mem_ker,map_mul,map_inv,hτ u,mul_inv_eq_one]
  apply and_congr_right
  rintro rfl
  constructor
  · intro he i
    exact (test_iff D s P l π ρ x y M hs hl hm hp g i).mp
      (fun z hz => he z (List.mem_flatMap.mpr ⟨i,hl i,hz⟩))
  · intro he z hz
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hz
    exact (test_iff D s P l π ρ x y M hs hl hm hp g i).mpr (he i) z h

end Blocks

end Mixed
end GI.LogSquared.Positions
end

