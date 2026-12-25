module

public import GIReduce.Table.Subset.BisectExact

@[expose] public section

/-!
# Exponential intersection bound for point-table matching

At most 2^m targets are tried. Every child has size at most the
ceiling of m/2. The coefficient five includes both children and the
intersection at their parent, even at the odd split of three points.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] [DecidableEq X] [Fintype X]
  (ρ : RightAction G X) (d : Domain X) (s : List G) (c : Cells G X)
  (f : ∀ q : Pair G, q.Reply) (next : Finset X → Finset X → Plan G (Result G))

def Bound (I : Finset X) := 2^(5*I.card)

omit [Fintype X] in
theorem halves_count (h : ∀ I J, ((next I J).requests f).length ≤ Bound I)
    (I J P Q : Finset X) (hp : P ⊆ I) (he : P.card = I.card/2) :
    ((halves next I J P Q).requests f).length ≤ 2^(5*(I.card-I.card/2)+2) := by
  let k := 5*(I.card-I.card/2)
  have h1 : ((next P Q).requests f).length ≤ 2^k :=
    (h P Q).trans (Nat.pow_le_pow_right (by decide) (show 5*P.card ≤ k by unfold k; omega))
  have h2 := h (I \ P) (J \ Q)
  rw [Bound,Finset.card_sdiff_of_subset hp,he] at h2
  have ht := meet_count f ((next P Q).run f) ((next (I \ P) (J \ Q)).run f)
  rw [halves,Query.requests_bind,Query.requests_bind,List.length_append,List.length_append,pow_add]
  have h3 : 0 < 2^k := by positivity
  unfold k at h1 h3
  omega

omit [Fintype X] in
theorem split_count (h : ∀ I J, ((next I J).requests f).length ≤ Bound I)
    (I J : Finset X) (he : I.card = J.card) (hi : 2 ≤ I.card) :
    ((split d next I J).requests f).length ≤ Bound I := by
  let k := I.card/2
  let P := d.first I k
  have hp : P ⊆ I := d.first_subset _ _
  have hP : P.card = I.card/2 := d.first_card _ (by omega)
  have hv := Query.visit_count (halves next I J P) f (d.targets J k)
    (fun Q _ => halves_count f next h I J P Q hp hP)
  dsimp only [split]
  rw [Query.requests_bind,Query.requests,List.append_nil]
  refine hv.trans ((Nat.mul_le_mul_right _ (d.targets_length _ _)).trans ?_)
  rw [← pow_add,Bound]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bisect_count (m : ℕ) (I J : Finset X) :
    ((bisect ρ d s c m I J).requests f).length ≤ Bound I := by
  induction m generalizing I J with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [bisect]
    split
    next h =>
      split
      · exact Nat.zero_le _
      split
      · exact (meet_count _ _ _).trans (Nat.one_le_two_pow)
      · exact split_count d f _ ih I J h (by omega)
    · exact Nat.zero_le _

end GI.Tables.Subset
