module

public import GITheory.Group.Semisimple.Alternatives
public import GITheory.Group.Sift
public import GIModel.Cost

@[expose] public section

/-!
# Order-only tests for exceptional simple groups

Both tests exclude the natural alternating and projective linear
families. A bound on the full automorphism group includes a bound on
the group via the faithful inner action. Conversely a group-order
bound alone gives a quadratic loss in the exponent for automorphisms.
The two sizes are kept separate so that only the local order estimate
pays this loss.
-/

namespace GI.Simple

universe u

def ExceptionalOrder (d a : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    EmbedsSym d T → ¬ NaturalAlternating T → ¬ ProjectiveLinear.{u,0} T →
      Nat.card T ≤ (Scales.mk d).P ^ a

def ExceptionalAut (d a : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    EmbedsSym d T → ¬ NaturalAlternating T → ¬ ProjectiveLinear.{u,0} T →
      Nat.card (MulAut T) ≤ (Scales.mk d).P ^ a

variable {T : Type*} [Group T] [Finite T] {k a b d : ℕ}

theorem log_generators (h : Nat.card T ≤ 2 ^ k) :
    ∃ s : List T, listGroup s = ⊤ ∧ s.length ≤ k := by
  classical
  let _ := Fintype.ofFinite T
  let t : List T := Finset.univ.toList
  refine ⟨compressGenerators t,?_,?_⟩
  · rw [listGroup_compressGenerators]
    exact top_unique (fun x _ => Subgroup.subset_closure
      (show x ∈ t from Finset.mem_toList.mpr (Finset.mem_univ x)))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (compressWith_order groupMember_spec t).trans ((Subgroup.card_le_card_group _).trans h)

theorem aut_square (h : Nat.card T ≤ 2 ^ k) :
    Nat.card (MulAut T) ≤ 2 ^ (k ^ 2) := by
  obtain ⟨s,hs,hl⟩ := log_generators h
  rw [pow_two,pow_mul]
  exact (aut_generators s hs hl).trans (Nat.pow_le_pow_left h _)

theorem aut_fourth (h : Nat.card T ≤ (Scales.mk d).P ^ a) :
    Nat.card (MulAut T) ≤ (2 ^ ((Scales.mk d).r ^ 4)) ^ (a ^ 2) := by
  rw [Scales.P,← pow_mul] at h
  have hu := aut_square h
  rw [mul_pow,← pow_mul] at hu
  rwa [← pow_mul]

theorem ExceptionalAut.order (h : ExceptionalAut.{u} d a) : ExceptionalOrder.{u} d a :=
  fun T _ _ _ _ hd ha hp => (Nat.card_le_card_of_injective _ conj_injective).trans (h T hd ha hp)

theorem SmallPresentations.aut (h : SmallPresentations.{u} d (Scales.mk d).P a b) :
    ExceptionalAut.{u} d (a * b) := by
  intro T _ _ _ _ hd ha hp
  obtain ⟨ht,s,hs,hl⟩ := h T hd ha hp
  rw [pow_mul]
  exact (aut_generators s hs hl).trans (Nat.pow_le_pow_left ht _)

end GI.Simple
