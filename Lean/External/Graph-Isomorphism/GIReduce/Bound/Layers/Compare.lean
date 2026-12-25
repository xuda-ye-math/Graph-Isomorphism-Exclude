module

public import GITheory.Bound.Layers.Action
public import GIReduce.Bound.Layers.Marked

@[expose] public section

/-!
# Agreement across a listed kernel at q permuted positions

The kernel is listed once. The faithful domain consists of two copies
of the permutation cover plus q copies of the kernel. The equalizer
only compares the q identity marks, and its subset spread uses the
capped search.
-/

namespace GI.Faithful.Layer

open GI.Position GI.Position.Batches GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {G H S : Type} [Group G] [Group H] [Group S] {q n : ℕ}
    (p : S →* Wreath G (Fin q)) (f : G →* H)
    (φ : S →* Equiv.Perm (Fin n)) (hi : Function.Injective φ)
    (D : Tables.Subset.Domain f.ker)

abbrev Pair (n : ℕ) := Fin n ⊕ Fin n

def paired : matched p f →* Equiv.Perm (Pair n) :=
  ((Equiv.Perm.sumCongrHom _ _).comp (φ.prodMap φ)).comp (matched p f).subtype

include hi in
theorem paired_injective : Function.Injective (paired p f φ) :=
  (Equiv.Perm.sumCongrHom_injective.comp (hi.prodMap hi)).comp
    (matched p f).subtype_injective

def pairs (n : ℕ) : List (Pair n) :=
  (List.finRange n).map Sum.inl ++ (List.finRange n).map Sum.inr

theorem pairs_full (x : Pair n) : x ∈ pairs n := by
  cases x with
  | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))

def positions (q : ℕ) : Tables.Subset.Domain (Points f q) where
  points := List.finRange q ×ˢ D.points
  distinct := (List.nodup_finRange q).product D.distinct
  full x := List.mem_product.mpr ⟨List.mem_finRange x.1,D.full x.2⟩

def domain : Domain (target p f) (Pair n ⊕ (Points f q × Unit)) :=
  Positions.combined _ (RightAction.ofPerm (paired p f φ))
    (by rw [RightAction.toPerm_ofPerm]; exact paired_injective p f φ hi)
    (pairs n) pairs_full (positions f D q).points (positions f D q).full [()] (by simp)

theorem domain_length :
    (domain p f φ hi D).points.length = n + n + q * D.points.length := by
  simp [domain,Positions.combined,pairs,positions,List.length_product,Nat.add_assoc]

variable [DecidableEq f.ker] [DecidableEq S] (a : GeneratorCoset (S × S))
    (ha : a.solutions ⊆ matched p f)

def run : Report (S × S) :=
  letI := Fintype.ofList D.points D.full
  MarkedGraph.run a ha (domain p f φ hi D) (positions f D q) (diagonal p f) (marks f q)

theorem run_exact (y : S × S) : y ∈ answers (run p f φ hi D a ha).answer ↔
    y ∈ a.solutions ∧ p y.1 = p y.2 := by
  let _ := Fintype.ofList D.points D.full
  rw [run,MarkedGraph.run_exact _ _ _ _ _ _ (preserves p f)]
  constructor
  · rintro ⟨hy,z,rfl,he⟩
    exact ⟨hy,(test p f z).mp he⟩
  rintro ⟨hy,he⟩
  exact ⟨hy,⟨y,ha hy⟩,rfl,(test p f ⟨y,ha hy⟩).mpr he⟩

theorem run_visits : (run p f φ hi D a ha).visits ≤ 2^(6*q) := by
  let _ := Fintype.ofList D.points D.full
  have h := MarkedGraph.run_visits a ha (domain p f φ hi D) (positions f D q)
    (diagonal p f) (marks f q) (preserves p f)
  rwa [marks_card] at h

theorem run_length {b : GeneratorCoset (S × S)} (hb : (run p f φ hi D a ha).answer = some b) :
    b.generators.length ≤ (4*n)^2 := by
  let _ := Fintype.ofList D.points D.full
  have h := MarkedGraph.run_length a ha (domain p f φ hi D) (positions f D q)
    (diagonal p f) (marks f q) (paired p f φ) (paired_injective p f φ hi) hb
  rw [Pair,Nat.card_sum,Nat.card_fin] at h
  rwa [show 4*n = n + n + (n + n) by omega]

end GI.Faithful.Layer
