module

public import GIReduce.Graph.Controller.Eligibility
public import GIReduce.Graph.Quadratic

@[expose] public section

/-!
# A quadratic budget for the one-sided greedy traversal

Each source component contributes exactly one leader. Every target
vertex in an equal-sized component pays for at most three filters
per source vertex. The resulting budget is just the left-to-right
portion of the reference table.
-/

namespace GI.Graph.Greedy

open Search SimpleGraph

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {r t : Rows n}

def rowBudget (r t : Rows n) (a : Fin n) := ∑ b, grant r t a b
def budget (r t : Rows n) := ∑ a, rowBudget r t a

theorem budget_leaders (r t : Rows n) :
    budget r t = ∑ a : {x : Fin n // leader r x = true}, rowBudget r t a.val := by
  unfold budget
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => leader r i = true)]
  have rest : ∑ a : {x : Fin n // ¬ leader r x = true}, rowBudget r t a.val = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp [rowBudget,grant,Bool.eq_false_iff.mpr a.property]
  rw [rest,Nat.add_zero]

section Components

variable [Fintype G.ConnectedComponent] [Fintype H.ConnectedComponent]

theorem sum_orders (G : SimpleGraph (Fin n)) [Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, Nat.card c = n := by
  let e : (Σ c : G.ConnectedComponent, c) ≃ Fin n := Equiv.sigmaFiberEquiv G.connectedComponentMk
  rw [← Nat.card_sigma, Nat.card_congr e]
  simp

theorem leader_mass (hr : Presents r G) :
    ∑ a : {x : Fin n // leader r x = true}, componentSize r a.val = n := by
  refine Eq.trans ?_ (sum_orders G)
  apply Fintype.sum_equiv (leadersEquiv hr)
  intro a
  exact size_component hr (G.connectedComponentMk a.val) ⟨a.val,rfl⟩

noncomputable def pairFee (i j : Index G H) : ℕ :=
  if Nat.card (carrier i) = Nat.card (carrier j)
    then 3 * Nat.card (carrier i) * Nat.card (carrier j) else 0

omit [Fintype G.ConnectedComponent] in
theorem budget_row_eq (hr : Presents r G) (ht : Presents t H)
    (c : G.ConnectedComponent) (a : c) (ha : leader r a.val = true) :
    rowBudget r t a.val = ∑ z : H.ConnectedComponent, pairFee (.inl c) (.inr z) := by
  classical
  let := fun z : H.ConnectedComponent => Fintype.ofFinite z
  let g := fun u : Σ z : H.ConnectedComponent, z => grant r t a.val u.2.val
  let split : (Σ z : H.ConnectedComponent, z) ≃ Fin n := Equiv.sigmaFiberEquiv H.connectedComponentMk
  have e : (∑ u, g u) = rowBudget r t a.val :=
    Fintype.sum_equiv split g
      (grant r t a.val) (fun _ => rfl)
  rw [← e, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  have term (b : z) :
      g ⟨z,b⟩ = if Nat.card c = Nat.card z then 3 * Nat.card c else 0 := by
    simp [g, grant, ha, size_component hr c a, size_component ht z b]
  simp only [term, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  change _ = if Nat.card c = Nat.card z then 3 * Nat.card c * Nat.card z else 0
  split <;> simp [Nat.mul_comm]

theorem budget_cross (hr : Presents r G) (ht : Presents t H) :
    budget r t = ∑ c : G.ConnectedComponent, ∑ z : H.ConnectedComponent,
      pairFee (.inl c) (.inr z) := by
  rw [budget_leaders]
  apply Fintype.sum_equiv (leadersEquiv hr)
  intro a
  exact budget_row_eq hr ht (G.connectedComponentMk a.val) ⟨a.val,rfl⟩ a.property

private theorem sum_elements {I : Type} [Fintype I] (f : I → ℕ) :
    ((elements I).map f).sum = ∑ i, f i := by
  rw [elements,List.map_ofFn,Fin.sum_ofFn]
  exact Fintype.sum_equiv (Finite.equivFin I).symm _ _ (fun _ => rfl)

theorem pair_count_sum :
    pairCount G H = ∑ i : Index G H, ∑ j : Index G H, pairFee i j := by
  unfold pairCount
  simp only [sum_elements]
  rfl

end Components

theorem budget_reference (hr : Presents r G) (ht : Presents t H) :
    budget r t ≤ pairCount G H := by
  let := Fintype.ofFinite G.ConnectedComponent
  let := Fintype.ofFinite H.ConnectedComponent
  rw [budget_cross hr ht,pair_count_sum,Fintype.sum_sum_type]
  apply le_trans _ (Nat.le_add_right _ _)
  apply Finset.sum_le_sum
  intro c _
  rw [Fintype.sum_sum_type]
  exact Nat.le_add_left _ _

theorem budget_quadratic (hr : Presents r G) (t : Rows n) : budget r t ≤ 3*n^2 := by
  let := Fintype.ofFinite G.ConnectedComponent
  rw [budget_leaders]
  calc
    _ ≤ ∑ a : {x : Fin n // leader r x = true}, 3 * componentSize r a.val * n := by
      apply Finset.sum_le_sum
      intro a _
      unfold rowBudget
      calc
        _ ≤ ∑ _ : Fin n, 3 * componentSize r a.val := by
          apply Finset.sum_le_sum
          intro b _
          unfold grant
          split <;> simp
        _ = _ := by simp [Nat.mul_comm]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, leader_mass hr]; ring

end GI.Graph.Greedy
