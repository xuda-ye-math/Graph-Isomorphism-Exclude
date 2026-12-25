module

public import Equivalence.Coverage
public import GITheory.Group.Classification.Bridge.Classical.Linear
public import GITheory.Group.Classification.Bridge.Classical.Unitary
public import GITheory.Group.Classification.Bridge.Classical.Orthogonal

@[expose] public section

/-!
# All six classical tags

Use the actual matrix witnesses in the AxiomMath catalogue. For the orthogonal
groups the quadratic forms and the regularity lemmas come from the same
catalogue. The projective bridge then identifies the ambient scalar kernel
with the full centre by simplicity and perfectness of the target.
-/

namespace GI.Equivalence

open Simple
open _root_.CFSG.Open _root_.CFSG.LieType.Universal.Spin
open _root_.CFSG.ClassicalGroups.Orthogonal

private theorem radical_bot {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (h : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Q.radical = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => h.1 x ?_
  intro y
  rw [hx.2, LinearMap.zero_apply]

variable {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem classical (h : _root_.CFSG.Milestones.ClassicalRep T) : ClassicalFamily T := by
  obtain ⟨t, n, p, f, ht⟩ := h
  rcases _root_.CFSG.Milestones.statedClassicalModel_tag_mem T t n p f ht with
    rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨⟨_,_,hn,_,_⟩,K,_,_,_,e⟩ := ht
    exact Or.inl (ClassicalBridge.linear (K := K) hn e)
  · obtain ⟨⟨hp,hf,_⟩,K,_,_,hK,e⟩ := ht
    exact Or.inr (Or.inr (Or.inl (ClassicalBridge.unitary (n := n) hp hf hK e)))
  · obtain ⟨⟨_,_,hn,_⟩,K,_,_,_,e⟩ := ht
    exact Or.inr (Or.inl (ClassicalBridge.symplectic (K := K) hn e))
  · obtain ⟨⟨hp,hf,hn,hp2⟩,K,_,_,hK,e⟩ := ht
    have hchar := ringChar_eq_of_card_eq hp hf hK
    have h2 : (2 : K) ≠ 0 := by
      rw [Ne, two_eq_zero_iff_ringChar_eq_two (hchar ▸ hp), hchar]
      exact hp2
    refine Or.inr (Or.inr (Or.inr (ClassicalBridge.orthogonal (quadOdd n K)
      (radical_bot (regular_quadOdd h2 hn).1) (by simp; omega) ?_)))
    rw [coe_quadOdd]
    exact e
  · obtain ⟨⟨_,_,hn⟩,K,_,_,_,e⟩ := ht
    refine Or.inr (Or.inr (Or.inr (ClassicalBridge.orthogonal (quadPlus n K)
      (radical_bot (regular_quadPlus (by omega)).1) (by simp; omega) ?_)))
    rw [coe_quadPlus]
    exact e
  · obtain ⟨⟨_,_,hn⟩,K,_,_,_,b,c,hirr,e⟩ := ht
    refine Or.inr (Or.inr (Or.inr (ClassicalBridge.orthogonal (quadMinus n K b c)
      (radical_bot (regular_quadMinus hn hirr).1) (by simp; omega) ?_)))
    rw [coe_quadMinus]
    exact e

end GI.Equivalence
