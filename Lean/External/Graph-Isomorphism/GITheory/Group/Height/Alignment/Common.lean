module

public import GITheory.Group.Height.Alignment.Price
public import GITheory.Group.Height.Alignment.Maximal
public import GITheory.Group.Height.Alignment.Decision

@[expose] public section

/-!
# The local child estimates for common projections

A nontrivial transitive orbit gives either the full task decrement or
a distinguished supported product. In the latter case its quotient,
and any further quotient, gives a whole unit of potential loss.
-/

namespace GI.Height.Alignment

open Subgroup

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H] {j : ℕ} {Φ : ℝ}

theorem quotient_drop (N : Subgroup G) [N.Normal] (hk : residual j G ≤ N)
    (hn : Nontrivial (G ⧸ N)) (hj : j+1 ≤ height H) (hm : mass G ≤ mass H)
    (hΦ : potential H ≤ Φ) : potential (G ⧸ N) + 1 ≤ Φ := by
  have hu : At j (G ⧸ N) := by
    apply residual.bot.mp
    rwa [← residual.map _ (QuotientGroup.mk'_surjective N),Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  exact (le_sub_iff_add_le.mp (potential.unit hn ((height.le_iff.mpr hu).trans_lt hj)
    ((mass.image _ (QuotientGroup.mk'_surjective _)).trans hm))).trans hΦ

variable {P T I : Type} [Group P] [Finite P] [Group T] [Finite I] {F A : Subgroup P}
    {t s o : ℕ} {p : I → F →* T} {e : T ≃* alternatingGroup (Fin t)}
    {hw : residual j A ≤ F.comap A.subtype} {u : I → Finset (Fin t)}

structure Distinguished (p : I → F →* T) (e : T ≃* alternatingGroup (Fin t))
    (hw : residual j A ≤ F.comap A.subtype) (s : ℕ) (u : I → Finset (Fin t)) (o : ℕ) (Φ : ℝ) :
    Prop extends Independent p e hw s u where
  threshold : Φ ≤ potential (Main (residual j A)) + Real.logb 2 (1 + 1/2^13)
  fraction : Fraction o (Nat.card I) t s
  majority : 2047 * o < 2048 * Nat.card I
  quotient : Nontrivial (A ⧸ residual j A) → potential (A ⧸ residual j A) + 1 ≤ Φ

omit [Finite I] in
theorem Distinguished.test (b : Distinguished p e hw s u o Φ) (hh : potential H ≤ Φ) :
    passes (height H) (mass H) (height (Main (residual j A))) (mass (Main (residual j A))) = true :=
  passes_iff.mpr (hh.trans b.threshold)

theorem Independent.decide (b : Independent p e hw s u) (ht : 5 ≤ t)
    (hII : ¬ Alternating.TypeI t) (hn : Nontrivial A) (hj : j+1 ≤ height H)
    (hm : mass A ≤ mass H) (hΦ : potential H ≤ Φ) (hd : Nat.card I ≤ o)
    (ho : o * Alternating.massAt t ≤ mass H) :
    potential A + 1/2^15 ≤ Φ ∨ Distinguished p e hw s u o Φ := by
  rcases le_total Φ (potential (Main (residual j A)) + Real.logb 2 (1 + 1/2^13)) with hl|hl
  · have hf := b.distinguished hd ho hj (hΦ.trans hl)
    exact Or.inr ⟨b,hl,hf,hf.majority ht hII,
      fun hq => quotient_drop _ le_rfl hq hj hm hΦ⟩
  exact Or.inl (b.common_drop ht hII hn hl)

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [F.Normal]

theorem common (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) (e : T ≃* alternatingGroup (Fin t))
    (r : Proper.Row p) (ha : Transitive A p) (hc : centralizer (F : Set P) = ⊥)
    (hu : At j (P ⧸ F)) (hp : ∀ i, Paid (j+1) (p i))
    (hn : Nontrivial A) (hj : j+1 ≤ height H) (hm : mass P ≤ mass H)
    (hΦ : potential H ≤ Φ) (hd : Nat.card I ≤ o) (ho : o * Alternating.massAt t ≤ mass H) :
    potential A + 1/2^15 ≤ Φ ∨
      ∃ (hw : residual j A ≤ F.comap A.subtype) (s : ℕ) (u : I → Finset (Fin t)),
        Distinguished p e hw s u o Φ := by
  rcases alternative main estimates ht hII e r ha hc hu hp hn hj hm with h|⟨hw,s,u,b⟩
  · left
    linarith
  exact (b.decide ht hII hn hj ((mass.mono A).trans hm) hΦ hd ho).imp_right fun h =>
    ⟨hw,s,u,h⟩

end GI.Height.Alignment
