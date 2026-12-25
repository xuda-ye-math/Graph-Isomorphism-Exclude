module

public import GITheory.Group.Services.Search.Small

@[expose] public section

/-!
# Enumerating a small group from its order computation

The sift chain already contains all the transversal lists. Form the
Cartesian products one level at a time, deepest level first. Every
intermediate list has length at most the group order, and the total
number of products is bounded by the order times the base length.
-/

namespace GI.Abelian.Realize.ChainElements

open GI.Sift GI.Service

variable {G X : Type} [Group G]

def read : Chain G X → List G
  | [] => [1]
  | (_,l) :: t => (read t ×ˢ l).map (fun p => p.1 * p.2)

theorem length (t : Chain G X) : (read t).length = order t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨x,l⟩ := p
    rw [read,List.length_map,List.length_product,order,ih]

def products : Chain G X → ℕ
  | [] => 0
  | p :: t => order (p :: t) + products t

variable [Fintype X] [DecidableEq X] {ρ : RightAction G X} {K : Subgroup G} {t : Chain G X}

theorem complete (h : Certified ρ K t) {g : G} (hg : g ∈ K) : g ∈ read t := by
  induction h generalizing g with
  | nil => simpa [read] using Subgroup.mem_bot.mp hg
  | cons x s h ih =>
    rw [read,List.mem_map]
    refine ⟨(_, _),List.mem_product.mpr ⟨ih (residual_inside ρ x s hg),
      representative_mem ρ x (orbitReps_one _ _ _) g⟩,?_⟩
    exact inv_mul_cancel_right _ _

theorem products_le [Finite G] (h : Certified ρ K t) :
    products t ≤ t.length * Nat.card K := by
  induction h with
  | nil => simp [products]
  | cons x s h ih =>
    have hk := (Certified.cons x s h).order_eq
    rw [products,hk,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add_right (ih.trans (Nat.mul_le_mul_left _
      (Subgroup.card_le_of_le inf_le_left))) _

theorem levels (ρ : RightAction G X) (l : List X) (s : List G) :
    (tentative ρ l s).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [tentative,List.length_cons,ih,List.length_cons]

variable (D : Domain G X) (s : List G)

def chain := tentative D.ρ D.points (strongList D.ρ D.points s)

theorem certified : Certified D.ρ (listGroup s) (chain D s) :=
  (strongList_correct D.ρ (isBase_of_faithful _ D.faithful _ D.covers (listGroup s))).2.2

theorem count : (read (chain D s)).length = D.order s := length _

theorem work [Finite G] : products (chain D s) ≤ Fintype.card X * D.order s := by
  apply (products_le (certified D s)).trans
  rw [chain,levels,D.length,D.order_eq]

end GI.Abelian.Realize.ChainElements
