module

public import GIReduce.LogSquared.Classical.SearchCharge

@[expose] public section

/-!
# Counting the calls of the fourth-power construction on matrix groups
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module GI.FiniteAlgebra Natural
open scoped MatrixGroups

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (H : Subgroup (GL ι F))

variable [Fintype F] [Group.IsPerfect H] [Fintype H] [DecidableEq H]
    {E K X : Type} [Field E] [Field K] [Algebra E K] [IsAlgClosed K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {T : Type} [Group T] [IsSimpleGroup T] [Finite T] {J : Subgroup (MulAut T)}
    {ℓ q a s : ℕ} [Fact ℓ.Prime]
    [DecidableEq E] [DecidableEq F]

def Counts {G A : Type} [Group G] [Fintype A] [DecidableEq A] [MulAction G A]
    (τ : G →* (X ≃ₗ[E] X)) (Q : ProjectiveRight E J X) (t : List G) : Prop :=
  ∀ {u : List A}, (∀ x, x ∈ u) → u.length ≤ Fintype.card A →
  ∀ {v : List (Fourth E X)} (hv : Spans E v),
  ∀ {forms : List (Dual E (Fourth E X))}, Spans E forms →
  ∀ {gens : List J}, listGroup gens = ⊤ →
    let R := squareRight (squareRight Q)
    let a := searchLength (Fintype.card A) (finrank E X)
    (tuples u a).length ≤ (finrank E X)^768 ∧
    SearchCounts (squareAction (squareAction τ)) R t (tuples u a) hv forms gens
      ((finrank E X)^4) ((finrank E X)^(768 + 8*GI.CFSG.Scale.outerPower))

theorem matrix_counts (main : GI.CFSG)
    (flag : Ladder.{0} (ι → F) ℓ q a (MonoidHom.id H) s) (sg : CentralSections.{0} H)
    (hℓ : (ℓ : K) ≠ 0) (hq : 0 < q) (ha : a ≤ 4) (hs : 20 ≤ s)
    (hn : Fintype.card ι = s) (hc : Nat.card F ≤ q^2)
    (f : H →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List H} (hall : ∀ g, g ∈ table) :
    Counts (A := ι → F) (reader (sg.projective Q (toInner f hJ)) hall) Q table := by
  have : FaithfulSMul H (ι → F) := natural_faithful H
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hv : Fintype.card (ι → F) ≤ q^(2*s) := by
    rw [Fintype.card_fun,hn,← Nat.card_eq_fintype_card,pow_mul]
    exact Nat.pow_le_pow_left hc _
  have hτ := reader_spec (sg.projective Q (toInner f hJ)) hall
  obtain ⟨hr,hdim⟩ := flag.search_bound sg hℓ hq ha hs Fintype.one_lt_card hv Q _ hi hd _ hτ
  have hA := natural_volume hq hv (t := 1) (by decide) (by rw [Nat.mul_one]; exact hdim)
  have hindex := index_budget f hJ main.outer_order hf hA
  intro u hu hlen v hvs forms hfs gens _
  have hb : (toInner f hJ).range.index * Fintype.card (Tuples (ι → F) (finrank E X)) ≤
      (finrank E X)^(768 + 8*GI.CFSG.Scale.outerPower) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul (search_volume _ (by omega)) hindex
  refine ⟨tuples_bound hlen (by omega),?_⟩
  have h := search_counts _ _ hvs _ (fourth_lifts Q _ _ hτ) hr hall (tuples_all hu _)
    (gens := gens) hfs hb
  rw [fourth_rank] at h
  exact h

end GI.LogSquared.Classical.Twist.Data
