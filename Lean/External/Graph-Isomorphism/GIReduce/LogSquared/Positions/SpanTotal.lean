module

public import GIReduce.LogSquared.Positions.SpanNode

@[expose] public section

/-!
# Counting the expanded product subspace queries across all reached sites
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

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)

variable (solver : ProductSolver D M x r)

def productCost (t : D.subgroup s) (B J : Short A w u r) : ℕ :=
  ((liveBranches D h s B J).map fun q =>
    ((atSite D M h s x y t B J q).requests (solver B)).length).sum

def productCalls : ℕ :=
  let pairs := (Finset.univ : Finset (Short A w u r × Short A w u r)).toList
  ((liveNames D h s).map fun t =>
    (pairs.map fun c => productCost D M h s x y solver t c.1 c.2).sum).sum

private theorem sum_uniform {α : Type} (l : List α) (f : α → ℕ) {a : ℕ} (hf : ∀ x ∈ l, f x ≤ a) :
    (l.map f).sum ≤ l.length*a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))) (hf x List.mem_cons_self)

theorem product_site_le (t : D.subgroup s) (B J : Short A w u r) :
    productCost D M h s x y solver t B J ≤ 2^((6+extra)*(r^2+(u+2))) := by
  let η := (D.subgroup s).subtype
  have hl := initial_generated D η (D.presentation h s).actual (D.presentation h s).actual_top h.slots
  have hk := branch_count D (namedMap D η) B J (initialList D h s) hl h.slots
  unfold productCost
  refine (sum_uniform _ _ (a := 2^(extra*(r^2+(u+2)))) ?_).trans ?_
  · exact fun q _ => byProducts_count D h s B (D.context M) _ _ _ (solver B)
  refine (Nat.mul_le_mul_right _ (hk.trans
    (Nat.pow_le_pow_left (show 48 ≤ 2^6 by decide) u))).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem productCalls_le :
    productCalls D M h s x y solver ≤
      2^(LinearLayout.mass A w + (8+extra)*(r^2+(u+2))) := by
  let pairs := (Finset.univ : Finset (Short A w u r × Short A w u r)).toList
  let C := (6+extra)*(r^2+(u+2))
  have hk : pairs.length ≤ 2^u*2^u := by
    unfold pairs
    rw [Finset.length_toList,Finset.card_univ,Fintype.card_prod]
    exact Nat.mul_le_mul (short_count r h.slots) (short_count r h.slots)
  have hm := (name_output D (D.subgroup s).subtype (D.presentation h s).actual
    (D.presentation h s).actual_top h.slots).2.1
  unfold productCalls
  refine (sum_uniform _ _ (a := pairs.length*2^C) ?_).trans ?_
  · intro t _
    exact sum_uniform pairs _ (fun c _ => product_site_le D M h s x y solver t c.1 c.2)
  refine (Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hk)).trans ?_
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold C
  nlinarith

end Chart

end Mixed
end GI.LogSquared.Positions
end

