module

public import GIReduce.Bound.Solvable.Run
public import GIReduce.Bound.Layers.Compare
public import GITheory.Group.Services.Search.Domain

@[expose] public section

/-!
# A fixed faithful domain for all elementary comparisons

Use exactly the two original permutation domains. No affine orbit is
appended to this domain, and all compression bounds use this same size.
-/

namespace GI.Faithful.Layer

open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {G H S : Type} [Group G] [Group H] [Group S] {q n : ℕ}
    {w : S →* Wreath G (Fin q)} {f : G →* H} {rate : ℕ}
    (φ : S →* Equiv.Perm (Fin n)) (hi : Function.Injective φ)

def fixedDomain : Service.Domain (S × S) (Pair n) where
  ρ := RightAction.ofPerm ((Equiv.Perm.sumCongrHom _ _).comp (φ.prodMap φ))
  faithful := by
    rw [RightAction.toPerm_ofPerm]
    exact Equiv.Perm.sumCongrHom_injective.comp (hi.prodMap hi)
  points := pairs n
  covers := pairs_full
  nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange n).map Sum.inl_injective,
      (List.nodup_finRange n).map Sum.inr_injective,?_⟩
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact Sum.inl_ne_inr

theorem pair_card : Fintype.card (Pair n) = n+n := by
  simp only [Pair,Fintype.card_sum,Fintype.card_fin]

theorem short_pair (D : Service.Domain (S × S) (Pair n)) {m : ℕ}
    (h : 2^m ≤ Nat.card (S × S)) : m ≤ (2*n)^2 := by
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (h.trans (card_le_degree_pow D.ρ D.faithful))
  rwa [Nat.card_eq_fintype_card,pair_card,← two_mul,← sq] at he

variable [DecidableEq S] [Finite S] (D : Service.Domain (S × S) (Pair n))
    (leaf : AtOne w f rate) (a : GeneratorCoset (S × S)) (ha : a.solutions ⊆ matched w f)

def fixedRun : Checked w rate (2^(6*q)) Finset.univ a :=
  compareAll leaf D.member D.member_iff a ha

theorem fixedRun_exact (x : S × S) : x ∈ answers (fixedRun D leaf a ha).data.answer ↔
    x ∈ a.solutions ∧ w x.1 = w x.2 :=
  compare_exact leaf D.member D.member_iff a ha x

theorem fixedRun_length {b : GeneratorCoset (S × S)}
    (hb : (fixedRun D leaf a ha).data.answer = some b) :
    b.generators.length ≤ (2*n)^2 :=
  short_pair D (compare_short leaf D.member D.member_iff a ha _ hb)

end GI.Faithful.Layer
