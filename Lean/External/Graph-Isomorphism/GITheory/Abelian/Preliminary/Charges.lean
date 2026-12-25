module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GITheory.Abelian.Preliminary.Drop
public import GITheory.Abelian.Preliminary.Ledger

@[expose] public section

/-!
# Charged branches for a preliminary request

The exceptional branch reserves two copies of every quotient. A direct
input uses only one copy. The second copy is needed by the diagonal
intersection after a split.
-/

namespace GI.Abelian.Preliminary

open GI.Height GI.Tasks Subgroup

variable {I : Type*} [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {v : I → ℕ} {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal]

def Cheap (K : I → Type) [∀ i, Group (K i)] [∀ i, Finite (K i)] (v : I → ℕ) :=
  total (fun i => mass (K i)) ≤ GI.CFSG.Scale.ledger * total v

structure Charges (v : I → ℕ) (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal] : Prop where
  half : ∀ i, 2 * mass (K i ⧸ E i) < mass (K i)
  ordinary : 2 * total (fun i => mass (K i ⧸ E i)) ≤ GI.CFSG.Scale.ledger * total v
  center : total (fun i => Nat.clog 2 (Nat.card (Subgroup.center (E i)))) ≤ total v

theorem Charges.step (a : Charges v E) (main : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (hm : 1 ≤ total v)
    {J : Type*} [Fintype J] (L : J → Type) [∀ j, Group (L j)] [∀ j, Finite (L j)]
    (hs : ∀ j, Nontrivial (L j) → ∃ k, IsSection (K k ⧸ E k) (L j))
    {x : Label} (hn : 0 ≤ x.potential) (hx : x.potential ≤ peak L) :
    Label.Step x (label K) := by
  obtain ⟨i⟩ : Nonempty I := by
    by_contra! he
    simp [total] at hm
  exact exceptional main estimates L a.half i hs hn hx

theorem Charges.single (a : Charges v E) :
    total (fun i => mass (K i ⧸ E i)) ≤ GI.CFSG.Scale.ledger * total v :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans a.ordinary

theorem direct_charges {c : ℕ} (bound : Simple.OuterOrder.{0} c) (hc : c ≤ GI.CFSG.Scale.window)
    (p : ∀ i, Admissible (K i) (v i)) (equiv : ∀ i j, Nonempty (K i ≃* K j)) :
    ((∀ i, ¬ success (K i)) ∧ Cheap K v) ∨
    ∃ E : ∀ i, Subgroup (K i), ∃ _ : ∀ i, (E i).Characteristic,
      (∀ i, Heavy.Accept (E i)) ∧ Charges v E := by
  rcases uniform equiv with h | ⟨F,hF,h⟩
  · exact Or.inl ⟨h,cap hc (small_ledger bound p h)⟩
  obtain ⟨q,z⟩ := large_ledger bound p h
  exact Or.inr ⟨F,hF,h,fun i => (h i).half,doubled hc ((Nat.le_add_right _ _).trans q),z⟩

end GI.Abelian.Preliminary
