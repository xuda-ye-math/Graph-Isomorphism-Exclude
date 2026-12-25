module

public import GIReduce.LogSquared.Positions.PrefixSites

@[expose] public section

/-!
# Summing the saved branch work over all pairs and heavy naming representatives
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

variable (src : Source D M h s x y)

def allSites : ℕ :=
  let pairs := (Finset.univ : Finset (Short A w u r × Short A w u r)).toList
  ((liveNames D h s).map fun t =>
    (pairs.map fun c => siteCost D M h s x y src t c.1 c.2).sum).sum

private theorem sum_le {α : Type} (l : List α) (f : α → ℕ) {a : ℕ} (hf : ∀ x ∈ l, f x ≤ a) :
    (l.map f).sum ≤ l.length*a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))) (hf x List.mem_cons_self)

theorem allSites_le :
    allSites D M h s x y src ≤
      2^(LinearLayout.mass A w + (43+2*extra)*(r^2+(u+2))) := by
  let pairs := (Finset.univ : Finset (Short A w u r × Short A w u r)).toList
  let C := (41+2*extra)*(r^2+(u+2))
  have hk : pairs.length ≤ 2^u*2^u := by
    unfold pairs
    rw [Finset.length_toList,Finset.card_univ,Fintype.card_prod]
    exact Nat.mul_le_mul (short_count r h.slots) (short_count r h.slots)
  have hm := (name_output D (D.subgroup s).subtype (D.presentation h s).actual
    (D.presentation h s).actual_top h.slots).2.1
  unfold allSites
  refine (sum_le _ _ (a := pairs.length*2^C) ?_).trans ?_
  · intro t ht
    exact sum_le pairs _ (fun c _ => site_le D M h s x y src t ht c.1 c.2)
  refine (Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hk)).trans ?_
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold C
  nlinarith

end Chart

end Mixed
end GI.LogSquared.Positions
end

