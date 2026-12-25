module

public import GITheory.LogSquared.Classical.Length
public import GITheory.LogSquared.Classical.Ground
public import GITheory.LogSquared.Classical.Variance

@[expose] public section

/-!
# Search on the original representation

The rational target is the dual of the fourth power. For the existence
proof, choose characters over the extension field and induce a subgroup
map. Neither the choice nor the extension appears in the fixed equations.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct GI.FiniteAlgebra Natural

variable {G E X A : Type*} [Group G] [Field E] [AddCommGroup X] [Module E X]
    [MulAction G A] [Fintype A] (τ : G →* (X ≃ₗ[E] X))

abbrev Tuples (A : Type*) [Fintype A] (h : ℕ) :=
  Fin (searchLength (Fintype.card A) h) → A

def SearchSpans (A : Type*) [MulAction G A] [Fintype A] :=
  fixedSpan (squareAction (squareAction τ)) (Tuples A (finrank E X)) = ⊤

variable [FiniteDimensional E X]

theorem Factors.search_spans {K W U Z I : Type*} [Field K] [Algebra E K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Group.IsPerfect G]
    [AddCommGroup U] [AddCommGroup Z] [Fintype U] [MulAction G U]
    [Fintype I] [MulAction G I] {ℓ : ℕ} [Fact ℓ.Prime] (σ : G →* (W ≃ₗ[K] W))
    (F : Factors U Z ℓ σ) (i : I) (φ : K ⊗[E] X →ₗ[K] W)
    (he : ∀ g : G, g • i = i → ∀ x, φ (extendAction K τ g x) = σ g (φ x))
    (hs : Simple (fun g => extendAction K τ g)) (hn : φ ≠ 0)
    {n m q s t : ℕ} (hI : Marked G A I n) (hU : Marked G A U m)
    (ha : 1 < Fintype.card A) (hq : Fintype.card A ≤ q^(2*s))
    (hd : q^(s*t) ≤ (finrank E X)^4) (hf : n ≤ 23*t) (hm : m ≤ 2*t) :
    SearchSpans τ A := by
  have h : fixedSpan (squareAction (squareAction τ)) (Four I × Twice U) = ⊤ :=
    F.ground_span τ σ i φ he hs hn
  exact top_unique (h.ge.trans ((hI.search hU ha hq hd hf hm).transfer _))

variable {J : Type*} [Group J] [Finite J]
    (Q : ProjectiveRight E J X) (μ : G →* J)

theorem search_family (ha : ∀ g, Align Q μ g (τ g)) (hs : SearchSpans τ A)
    (hh : 0 < finrank E X) :
    Nonempty (Family (dualAction (squareRight (squareRight Q)))
      ((finrank E X)^772 * μ.range.index)) := by
  have cover := fixed_family _ _ _ (fourth_lifts Q μ τ ha)
    (fun g (i : Tuples A (finrank E X)) => g • i)
    (fun g h i e => by rw [mul_smul,e,inv_smul_smul]) hs
  obtain ⟨D⟩ := cover
  refine ⟨⟨D.lines,D.size.trans ?_,D.rational,D.closed,D.spans⟩⟩
  rw [fourth_rank,Fintype.card_fun,Fintype.card_fin]
  calc
    _ ≤ (finrank E X)^4 * (μ.range.index * (finrank E X)^768) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (search_volume _ hh))
    _ = _ := by
      rw [Nat.mul_comm μ.range.index,← Nat.mul_assoc,← pow_add]

end GI.LogSquared.Classical.Twist.Data
