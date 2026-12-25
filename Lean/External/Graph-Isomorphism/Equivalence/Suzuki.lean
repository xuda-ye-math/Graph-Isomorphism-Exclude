module

public import Equivalence.Coverage

@[expose] public section

/-!
# The Suzuki generators in the two conventions

Over a field of order 2^(2a+1) put θ(x) = x^(2^(a+1)). The diagonal
parameter l of the AxiomMath catalogue corresponds to c = l^(2^a)
in the graph library. In particular θ(c) = l, and all c occur.
-/

namespace GI.Equivalence

open _root_.CFSG.Blueprint

variable {K : Type} [Field K] {a : ℕ} {π : K ≃+* K}

private theorem translation (hπ : ∀ x, π x = x ^ 2 ^ (a+1)) (x y : K) :
    suzukiS a x y = Suzuki.S π x y := by
  simp only [suzukiS, suzukiN, Suzuki.S, hπ, pow_add, pow_one, mul_comm]

private theorem reversal : suzukiW K = Suzuki.T K := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem diagonal (l c : Kˣ) (hc : c = l ^ (2 ^ a : ℕ)) (hl : π c.val = l.val) :
    suzukiD a l = Suzuki.D π c := by
  have he : (2 ^ a : ℤ) = ((2 ^ a : ℕ) : ℤ) := by simp
  rw [Suzuki.D, hl, suzukiD, show (-1 : ℤ) - 2 ^ a = -(1 + 2 ^ a) by omega,
    zpow_neg, zpow_neg, zpow_add, zpow_one, he, zpow_natCast, ← hc, mul_comm l c]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]

private theorem group_eq (hπ : ∀ x, π x = x ^ 2 ^ (a+1))
    (hcard : Nat.card K = 2 ^ (2*a+1)) [Finite K] : suzukiGroup a K = Suzuki.group π := by
  let _ : Fintype K := Fintype.ofFinite K
  have hinv (x : K) : π (x ^ 2 ^ a) = x := by
    rw [hπ, ← pow_mul, ← pow_add, show a + (a+1) = 2*a+1 by omega,
      ← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hD (l : Kˣ) : suzukiD a l = Suzuki.D π (l ^ (2 ^ a : ℕ)) :=
    diagonal l _ rfl (by rw [Units.val_pow_eq_pow_val, hinv])
  unfold suzukiGroup Suzuki.group
  congr 1
  ext g
  constructor
  · rintro (⟨x,y,h⟩ | ⟨l,h⟩ | h)
    · exact Or.inl ⟨x, y, Units.ext (h.trans (translation hπ x y))⟩
    · exact Or.inr (Or.inl ⟨_, Units.ext (h.trans (hD l))⟩)
    · exact Or.inr (Or.inr (Units.ext (h.trans reversal)))
  · rintro (⟨x,y,rfl⟩ | ⟨c,rfl⟩ | rfl)
    · exact Or.inl ⟨x, y, (translation hπ x y).symm⟩
    · let l := Units.map π.toMonoidHom c
      have hc : l ^ (2 ^ a : ℕ) = c := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val]
        exact π.injective (hinv _)
      exact Or.inr (Or.inl ⟨l, (diagonal l c hc.symm rfl).symm⟩)
    · exact Or.inr (Or.inr reversal.symm)

/-- Equality of generator closures supplies the full group isomorphism. -/
theorem suzuki {T : Type} [Group T] {p f : ℕ} (h : SuzukiModel T p f) :
    Simple.SuzukiFamily.{0,0} T := by
  obtain ⟨rfl,a,_,K,_,_,rfl,hK,⟨e⟩⟩ := h
  let _ : CharP K 2 := Maroti.charP_of_card_eq Nat.prime_two (by omega) hK
  let π := iterateFrobeniusEquiv K 2 (a+1)
  have hπ (x : K) : π x = x ^ 2 ^ (a+1) := iterateFrobeniusEquiv_def K 2 (a+1) x
  refine ⟨K, inferInstance, inferInstance, π, ?_,
    ⟨(MulEquiv.subgroupCongr (group_eq hπ hK)).symm.trans e.symm⟩⟩
  let _ : Fintype K := Fintype.ofFinite K
  intro x
  rw [hπ, hπ, ← pow_mul, ← pow_add, show a+1+(a+1) = (2*a+1)+1 by omega,
    pow_succ, pow_mul, ← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]

end GI.Equivalence
