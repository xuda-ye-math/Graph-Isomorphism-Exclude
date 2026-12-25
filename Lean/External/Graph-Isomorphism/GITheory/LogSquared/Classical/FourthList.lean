module

public import GITheory.LogSquared.Classical.FixedList
public import GITheory.LogSquared.Classical.ClassifiedLines

@[expose] public section

/-!
# From rational fixed spaces to an explicit list on the dual fourth power
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable {G A J : Type*} [Group G] [Group J] [Finite J] [Fintype A]
    [DecidableEq A] [MulAction G A] [DecidableEq E] [FiniteDimensional E V]
    (τ : G →* (V ≃ₗ[E] V)) (Q : ProjectiveRight E J V) (μ : G →* J)
    {s : List (Fourth E V)}

theorem fourth_list (ha : ∀ g, Align Q μ g (τ g)) (h : SearchSpans τ A)
    {c : ℕ} (hc : μ.range.index ≤ (finrank E V)^(8*c)) (hd : 0 < finrank E V)
    {t : List G} (ht : ∀ g, g ∈ t) {u : List A} (hu : ∀ i, i ∈ u) (hs : Spans E s)
    {fs : List (Dual E (Fourth E V))} (hf : Spans E fs)
    {gens : List J} (hg : listGroup gens = ⊤) :
    let R := dualAction (squareRight (squareRight Q))
    let a := searchLength (Fintype.card A) (finrank E V)
    FullList R ((finrank E V)^(772 + 8*c))
      (fixedList (squareAction (squareAction τ)) R t (tuples u a) hs fs gens
        ((finrank E V)^(768 + 8*c))) := by
  have hb : μ.range.index * Fintype.card (Tuples A (finrank E V)) ≤
      (finrank E V)^(768 + 8*c) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul (search_volume _ hd) hc
  have he := fixedList_spec _ _ μ (fourth_lifts Q μ τ ha) h ht (tuples_all hu _) hs hf hg hb
  rw [fourth_rank,← pow_add,← Nat.add_assoc] at he
  exact he

end GI.LogSquared.Classical.Twist.Data
