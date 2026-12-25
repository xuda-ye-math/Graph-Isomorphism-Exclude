module

public import GITheory.FPT.Ledger
public import GITheory.Abelian.Preliminary.Aggregate.Factor
public import GITheory.Abelian.Preliminary.Charges

@[expose] public section

/-!
# A uniform branch on split inputs

The containing groups are tested first. Transport of pairs forces
simultaneous containment or simultaneous avoidance of the distinguished
subgroups. All returned prices refer to the actual block kernels.
-/

namespace GI.Abelian.Preliminary.Aggregate

open GI.Height Subgroup

variable {I : Type*} {J : I → Type} [∀ i, Group (J i)] [∀ i, Finite (J i)]
    (R : ∀ i, Subgroup (J i))

def Pairs := ∀ i j, ∃ e : J i ≃* J j, (R i).map e.toMonoidHom = R j

omit [∀ i, Finite (J i)] in
theorem Pairs.equivalent (t : Pairs R) (i j : I) :
    Nonempty (J i ≃* J j) := by
  obtain ⟨e,_⟩ := t i j
  exact ⟨e⟩

theorem Pairs.containment (t : Pairs R) {E : ∀ i, Subgroup (J i)} [∀ i, (E i).Normal]
    (h : ∀ i, Heavy.Accept (E i)) :
    (∀ i, E i ≤ R i) ∨ (∀ i, ¬ E i ≤ R i) := by
  by_cases a : ∃ i, E i ≤ R i
  · obtain ⟨i,hi⟩ := a
    left
    intro j
    obtain ⟨e,he⟩ := t i j
    exact ((h i).transport (h j) e).ge.trans ((map_mono hi).trans he.le)
  exact Or.inr (not_exists.mp a)

variable [Fintype I] [∀ i, (R i).Normal] {v : I → ℕ} {c : ℕ}

theorem charges (bound : Simple.OuterOrder.{0} c) (hc : c ≤ GI.CFSG.Scale.window)
    (p : ∀ i, Admissible (J i) (v i)) (t : Pairs R) :
    Cheap (fun i => ↥(R i)) v ∨
    ∃ E : ∀ i, Subgroup (J i), ∃ _ : ∀ i, (E i).Characteristic,
      (∀ i, Heavy.Accept (E i)) ∧ (∀ i, E i ≤ R i) ∧
      Charges v (fun i => (E i).subgroupOf (R i)) := by
  rcases direct_charges bound hc p (t.equivalent R) with h | ⟨E,hE,h,a⟩
  · exact Or.inl (le_trans (Finset.sum_le_sum fun i _ => mass.mono (R i)) h.2)
  rcases t.containment R h with all | none
  · right
    refine ⟨E,hE,h,all,fun i => contained _ (h i) (all i),?_,?_⟩
    · exact (Nat.mul_le_mul_left 2
        (Finset.sum_le_sum fun i _ => quotient_mass (E := E i) (R i))).trans a.ordinary
    exact Finset.sum_le_sum fun i _ => bits _ (p i) (all i)
  left
  obtain ⟨r⟩ := prices bound p
  have small : total (fun i => mass (R i)) ≤ (291+4*c)*total v :=
    total_le (fun i => (missed _ (h i) (none i)).trans (r.large h i))
  exact small.trans (Nat.mul_le_mul_right _ (by have := GI.CFSG.Scale.ledger_triple hc; omega))

end GI.Abelian.Preliminary.Aggregate
