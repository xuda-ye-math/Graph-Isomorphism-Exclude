module

public import GITheory.Group.Classical.Block

@[expose] public section

/-!
# A uniform bound for groups containing paired linear blocks

There are no restrictions on the rest of the action beyond the
cardinality of the additional summand. In particular, both determinant
and commutator subgroups can be used as covers if they contain the
paired special linear action.
-/

namespace GI.ClassicalGroup

open Matrix
universe u v

abbrev Pair (k : ℕ) := Fin k ⊕ Fin k

variable {F Z T : Type*} [Field F] [Finite F] [AddCommGroup Z] [Module F Z]
  [Finite Z] [Group T] {k c d : ℕ}

/-- An ambient linear subgroup containing all the paired blocks. -/
def Contains (σ : F ≃+* F)
    (G : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)) : Prop :=
  ∀ g : SpecialLinearGroup (Pair k) F, block σ Z g ∈ G

omit [Field F] [Finite F] [AddCommGroup Z] [Module F Z] [Finite Z] in
theorem space_bound (hz : Nat.card Z ≤ (Nat.card F ^ k) ^ c) :
    Nat.card (Space (Pair k) F Z) ≤ (Nat.card F ^ k) ^ (4+c) := by
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_sum,Nat.card_fin,
    ← mul_assoc,← pow_add,pow_add (Nat.card F ^ k) 4 c]
  rw [← pow_mul]
  simpa only [show k + k + (k + k) = k * 4 by omega] using
    Nat.mul_le_mul_left (Nat.card F ^ (k * 4)) hz

/-- The exponent from an extra `c` dimensions per extension degree. -/
def exponent (c : ℕ) : ℕ := (2*(4+c))^2 * (4+2*((4+c)*(2*2)))

theorem Contains.aut [Finite T] [IsSimpleGroup T] [NeZero k] {σ : F ≃+* F}
    {G : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)}
    (h : Contains σ G) (q : G →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center G) (hz : Nat.card Z ≤ (Nat.card F ^ k) ^ c)
    (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ exponent c := by
  let f := (block (ι := Pair k) σ Z).codRestrict G h
  have hf : Function.Injective f :=
    fun _ _ he => block_injective σ (congrArg Subtype.val he)
  let i : Pair k := .inl 0
  let j : Pair k := .inr 0
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨v,ℓ,hr⟩ := block_rank (Z := Z) σ hij
  exact estimate G.subtype Subtype.val_injective q hq hk f hf (space_bound hz)
    hij (show Simple.LowRank G.subtype _ 2 from ⟨v,ℓ,hr⟩) hd

end GI.ClassicalGroup

namespace GI.Simple

universe u v

/-- One shape of linear cover encompasses paired actions for both
symmetric forms and Hermitian forms. The quotient need only be central. -/
def PairedLinear (T : Type u) [Group T] (c : ℕ) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (F Z : Type v) (_ : Field F) (_ : AddCommGroup Z)
    (_ : Module F Z) (_ : Finite F) (_ : Finite Z) (σ : F ≃+* F)
    (G : Subgroup (ClassicalGroup.Space (ClassicalGroup.Pair k) F Z ≃ₗ[F]
      ClassicalGroup.Space (ClassicalGroup.Pair k) F Z)) (q : G →* T),
    ClassicalGroup.Contains σ G ∧ Function.Surjective q ∧ q.ker ≤ Subgroup.center G ∧
      Nat.card Z ≤ (Nat.card F ^ k) ^ c

theorem PairedLinear.small_aut {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    {d c : ℕ} (h : PairedLinear.{_,v} T c) (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ ClassicalGroup.exponent c := by
  obtain ⟨k,_,F,Z,_,_,_,_,_,σ,G,q,hg,hq,hk,hz⟩ := h
  exact hg.aut q hq hk hz hd

end GI.Simple
