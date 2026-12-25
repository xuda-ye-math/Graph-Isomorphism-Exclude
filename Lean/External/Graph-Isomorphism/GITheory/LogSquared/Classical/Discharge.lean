module

public import GITheory.LogSquared.Classical.SearchSpace
public import GITheory.LogSquared.Classical.Climb

@[expose] public section

/-!
# Discharging the stabilizer map at the original group

All auxiliary modules, character data and marked tuples are eliminated
before formulating the rational search. At least one step has been taken
when the original irreducible action is nontrivial in large rank.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct GI.FiniteAlgebra Natural

variable {G E X A : Type*} [Group G] [Group.IsPerfect G] [Field E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    [MulAction G A] [Fintype A] (τ : G →* (X ≃ₗ[E] X))
    {K : Type*} [Field K] [Algebra E K] {ℓ q a s t : ℕ} [Fact ℓ.Prime]

theorem marked_tuples (G A : Type*) [Group G] [MulAction G A] (n : ℕ) :
    Marked G A (Fin n → A) n := by
  exact fun v => ⟨v,fun _ h => funext h⟩

theorem Track.spans (h : Track A (MonoidHom.id G) (extendAction K τ) ℓ q a s t)
    (hi : Simple (fun g => extendAction K τ g)) (ht : 0 < t)
    (ha : 1 < Fintype.card A) (hq : Fintype.card A ≤ q^(2*s)) :
    SearchSpans τ A := by
  obtain ⟨_,hd,U,Z,_,_,_,_,W,_,_,_,σ,⟨F⟩,hU,n,v,φ,hn,hφ,he⟩ := h
  rw [Module.finrank_baseChange] at hd
  have e : ∀ g : G, g • v = v → ∀ x, φ (extendAction K τ g x) = σ g (φ x) :=
    fun g hg => he g (fun i => congrFun hg i)
  exact F.search_spans τ σ v φ e hi hφ (marked_tuples G A n) hU ha hq hd (by omega) le_rfl

theorem Track.family {J : Type*} [Group J] [Finite J]
    (h : Track A (MonoidHom.id G) (extendAction K τ) ℓ q a s t)
    (hi : Simple (fun g => extendAction K τ g)) (ht : 0 < t)
    (ha : 1 < Fintype.card A) (hq : Fintype.card A ≤ q^(2*s))
    (Q : ProjectiveRight E J X) (μ : G →* J) (hl : ∀ g, Align Q μ g (τ g))
    (hh : 0 < finrank E X) :
    Nonempty (Family (dualAction (squareRight (squareRight Q)))
      ((finrank E X)^772 * μ.range.index)) :=
  search_family τ Q μ hl (h.spans τ hi ht ha hq) hh

end GI.LogSquared.Classical.Twist.Data
