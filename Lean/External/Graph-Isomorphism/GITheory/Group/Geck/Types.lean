module

public import GITheory.Group.Geck.Small
public import GITheory.Group.Geck.Exceptional
public import GITheory.Group.Geck.Eight
public import GITheory.Group.Geck.Intermediate

@[expose] public section

/-!
# Bounds from the Cartan type alone

The split calculation uses the dimension of the Geck construction.
For the two diagram-field twists, the unique trivalent vertices of
the standard matrices are checked directly. No root count or choice
of a fixed vertex is part of the input.
-/

namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}

def SplitType (b : P.Base) : Prop :=
  HasCartan b CartanMatrix.G₂ ∨ HasCartan b CartanMatrix.F₄ ∨
  HasCartan b (CartanMatrix.E 6) ∨ HasCartan b (CartanMatrix.E 7) ∨
  HasCartan b (CartanMatrix.E 8)

def TwistedType (b : P.Base) (e : ℕ) : Prop :=
  (HasCartan b (CartanMatrix.D 4) ∧ e = 3) ∨
  (HasCartan b (CartanMatrix.E 6) ∧ e = 2)

theorem HasCartan.laced (h : HasCartan b A) (hs : ∀ i j, A i j = A j i) :
    SimplyLaced b := by
  obtain ⟨s,hs'⟩ := h
  intro i j
  obtain ⟨i,rfl⟩ := s.surjective i
  obtain ⟨j,rfl⟩ := s.surjective j
  rw [hs',hs',hs]

def degree (A : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) : ℕ :=
  (Finset.univ.filter (fun j => j ≠ i ∧ A i j ≠ 0)).card

theorem HasCartan.vertex (h : HasCartan b A) (t : Fin r)
    (ht : ∀ i, degree A i = 3 ↔ i = t) : ∃! j : b.support, Branch j := by
  obtain ⟨s,hs⟩ := h
  have hd (i : Fin r) : Branch (s i) ↔ i = t := by
    have he (j : Fin r) : j ≠ i ∧ A i j ≠ 0 ↔ Neighbour (s i) (s j) := by
      unfold Neighbour
      rw [hs]
      exact and_congr (not_congr s.injective.eq_iff).symm Iff.rfl
    unfold Branch
    rw [← Nat.card_congr (s.subtypeEquiv he),Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact ht i
  refine ⟨s t,(hd t).mpr rfl,?_⟩
  intro j hj
  obtain ⟨i,rfl⟩ := s.surjective j
  exact congrArg s ((hd i).mp hj)

theorem TwistedType.vertex {e : ℕ} (h : TwistedType b e) :
    SimplyLaced b ∧ ∃! j : b.support, Branch j := by
  rcases h with ⟨h,_⟩ | ⟨h,_⟩
  · exact ⟨h.laced (by intro i j; fin_cases i <;> fin_cases j <;> decide),h.vertex 1 (by decide +kernel)⟩
  · exact ⟨h.laced (by intro i j; fin_cases i <;> fin_cases j <;> decide),h.vertex 3 (by decide +kernel)⟩

variable [Fintype ι] [P.IsReduced]

theorem SplitType.size (h : SplitType b) : b.support.card + Nat.card ι ≤ 248 := by
  rcases h with h|h|h|h|h
  · rw [h.rank]; have := h.card Code.g2; omega
  · rw [h.rank]; have := h.card Code.f4; omega
  · rw [h.rank]; have := h.card Code.e6; omega
  · rw [h.rank]; have := h.card Code.e7; omega
  · rw [h.rank]; have := h.card Code.e8; omega

theorem TwistedType.size {e : ℕ} (h : TwistedType b e) :
    2*(e*(b.support.card + Nat.card ι)^2) ≤ 248^2 := by
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · rw [h.rank]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_left (h.card Code.d4) _) _))).trans (by decide)
  · rw [h.rank]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_left (h.card Code.e6) _) _))).trans (by decide)

end GI.Geck
