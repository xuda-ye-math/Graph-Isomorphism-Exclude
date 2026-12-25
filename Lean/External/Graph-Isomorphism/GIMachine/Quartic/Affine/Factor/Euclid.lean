module

public import GIMachine.Quartic.Affine.Factor.Operations

@[expose] public section

/-!
# Division steps and exact Euclidean remainders

The gcd used by the trace tests is the unnormalized Euclidean gcd.
Stop when the first entry is zero. Each earlier update strictly
decreases its degree, with the zero polynomial handled separately.
-/

noncomputable section

namespace GI.RAM.Quartic.Factor

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit First.Image

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]} {x : ∀ a, L a} {n : α → ℕ}

theorem Written.power (hf : Written Γ b f) (v : Visible Γ b) (hn : Num Γ n) :
    Written Γ b (fun a => f a ^ n a) := by
  let state := fun a j => code (b a) (f a ^ j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => state z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have start : Word Γ (fun a => state a 0) :=
    (Written.constant v v.one).word.congr fun a => by simp only [state,pow_zero,map_one]
  have old : Written Δ (fun z => b z.1) (fun z => f z.1 ^ z.2) := Word.input Δ none
  have step : Word Δ (fun z => state z.1 (z.2+1)) :=
    (old.mul (hf.weaken inc) (v.weaken inc)).word.congr fun z => by simp only [state,pow_succ]
  apply Word.iterate (v := state) start hn step
    (capacity_num v.prime ((hn.mul hf.degree).add (Num.const _ 1)) v.size)
  intro a i hi
  exact code_length _ _ (natDegree_pow_le.trans (Nat.mul_le_mul_right _ hi))

namespace Euclid

variable {K : Type} [Field K] [DecidableEq K]

def advance (z : K[X] × K[X]) :=
  if z.1 = 0 then z else (z.2 % z.1,z.1)

def state (P Q : K[X]) : ℕ → K[X] × K[X]
  | 0 => (P,Q)
  | j+1 => advance (state P Q j)

theorem invariant (P Q : K[X]) (j : ℕ) :
    let z := state P Q j
    (z.1 ≠ 0 → z.1.natDegree + j ≤ P.natDegree) ∧
    z.1.natDegree ≤ P.natDegree ∧ z.2.natDegree ≤ P.natDegree + Q.natDegree ∧
    EuclideanDomain.gcd z.1 z.2 = EuclideanDomain.gcd P Q := by
  induction j with
  | zero => exact ⟨fun _ => le_rfl,le_rfl,Nat.le_add_left _ _,rfl⟩
  | succ j ih =>
    let z := state P Q j
    obtain ⟨h,h₁,h₂,hg⟩ := ih
    rw [state,advance]
    split
    · rename_i hz
      exact ⟨fun ht => (ht hz).elim,h₁,h₂,hg⟩
    · rename_i hz
      have hl : z.2 % z.1 ≠ 0 → (z.2 % z.1).natDegree + (j + 1) ≤ P.natDegree := by
        intro hr
        have ht := natDegree_lt_natDegree hr (degree_mod_lt z.2 hz)
        have hu : z.1.natDegree + j ≤ P.natDegree := h hz
        omega
      refine ⟨hl,?_,h₁.trans (Nat.le_add_right _ _),(EuclideanDomain.gcd_val _ _).symm.trans hg⟩
      change (z.2 % z.1).natDegree ≤ _
      by_cases hr : z.2 % z.1 = 0
      · rw [hr,natDegree_zero]
        exact Nat.zero_le _
      exact (Nat.le_add_right _ _).trans (hl hr)

theorem result (P Q : K[X]) :
    (state P Q (P.natDegree+1)).2 = EuclideanDomain.gcd P Q := by
  obtain ⟨h,_,_,hg⟩ := invariant P Q (P.natDegree + 1)
  have hz : (state P Q (P.natDegree+1)).1 = 0 := by
    by_contra hn
    have := h hn
    omega
  rwa [hz,EuclideanDomain.gcd_zero_left] at hg

end Euclid
end GI.RAM.Quartic.Factor
