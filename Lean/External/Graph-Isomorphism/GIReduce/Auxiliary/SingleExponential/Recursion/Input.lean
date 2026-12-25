module

public import GIReduce.Auxiliary.Normalization.Combine

@[expose] public section

/-!
# Translated exact requests and necessary restrictions

A problem supplies the letter action and its solution set. The group under
consideration and the right translation are separate from this problem.
In particular, the tail need not be in the current subgroup. A restriction
can pass all labels, reject every label, or return a single smaller coset.
Only the first two cases certify an exact answer.
-/

namespace GI.Auxiliary.SingleExponential.Recursion

open Equiv Normalization GI.FiniteAlgebra.Transport GI.Position.BudgetTest

structure Instance where
  G : Type
  X : Type
  [group : Group G]
  [decG : DecidableEq G]
  [letters : Fintype X]
  [decX : DecidableEq X]
  π : G →* Perm X
  D : Normalization.Data π
  T : Set G
  ht : TernaryClosed T
  M : ℕ
  hM : 0 < M

attribute [instance] Instance.group Instance.decG Instance.letters Instance.decX

namespace Instance

variable (q : Instance)

abbrev degree := Fintype.card q.X

def target (K : Subgroup q.G) (z : q.G) := q.T ∩ RightSet K z

theorem closed (K : Subgroup q.G) (z : q.G) : TernaryClosed (q.target K z) :=
  fun _ _ _ h₁ h₂ h₃ => ⟨q.ht h₁.1 h₂.1 h₃.1, rightSet_ternary K z h₁.2 h₂.2 h₃.2⟩

theorem membership (K : Subgroup q.G) (z g : q.G) :
    g * z ∈ q.target K z ↔ g * z ∈ q.T ∧ g ∈ K := by
  simp [target, mem_rightSet]

theorem restore (K : Subgroup q.G) (z : q.G) :
    (fun g : K => g.val * z) '' {g : K | g.val * z ∈ q.T} = q.target K z := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (q.membership K z x.val).mpr ⟨hx,x.property⟩
  · rintro ⟨hg,hk⟩
    exact ⟨⟨g*z⁻¹,hk⟩, by simpa, inv_mul_cancel_right g z⟩

inductive Restriction (K : Subgroup q.G) (z : q.G) where
  | empty (h : q.target K z = ∅)
  | full (h : RightSet K z ⊆ q.T)
  | proper (l : List q.G) (r : q.G) (small : listGroup l < K) (inside : r ∈ RightSet K z)
      (contains : q.target K z ⊆ RightSet (listGroup l) r)

variable {q} {K L : Subgroup q.G} {z r : q.G}

theorem keep (h : L ≤ K) (hr : r ∈ RightSet K z)
    (hs : q.target K z ⊆ RightSet L r) : q.target L r = q.target K z := by
  refine Set.Subset.antisymm ?_ fun _ hg => ⟨hg.1,hs hg⟩
  rintro g ⟨hg,hl⟩
  have hk := K.mul_mem (h hl) hr
  exact ⟨hg, by simpa [mem_rightSet, mul_assoc] using hk⟩

def reject (he : q.target K z = ∅) : Output (q.target K z) :=
  ⟨none, he.symm, fun _ h => by contradiction⟩

def accept (l : List q.G) (hl : listGroup l = K)
    (hs : 2^l.length ≤ Nat.card q.G) (ha : RightSet K z ⊆ q.T) :
    Output (q.target K z) where
  answer := some ⟨l,z⟩
  exact := by
    change RightSet (listGroup l) z = q.T ∩ RightSet K z
    rw [hl, Set.inter_eq_self_of_subset_right ha]
  short := by
    rintro a ha
    cases Option.some.inj ha
    exact hs

end Instance
end GI.Auxiliary.SingleExponential.Recursion
