module

public import GITheory.Group.Height.Outer.PSp.Recognize.Incidence
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# A small conjugacy class forces a small radical

If a conjugacy class has fewer members than the ambient vector space,
a one-dimensional frame has fewer than q^r extensions to conjugates,
where r is the radical dimension. A two-dimensional frame then
forces r = n. A third vector would contradict the incidence bound.
-/

namespace GI.Height.OuterBudget.Symp.Recognize

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

open Module Submodule


variable {g : Sp ℓ} {W U : Submodule F (E × E)}

theorem count_antitone [Finite (Sp ℓ)] (h : W ≤ U) : count g U ≤ count g W :=
  Nat.card_le_card_of_injective
    (fun a : candidates g U => (⟨a.val,a.property.1,h.trans a.property.2⟩ : candidates g W))
    (fun _ _ he => Subtype.ext (congrArg (fun t : candidates g W => t.val) he))

private theorem strip {A B D R s : ℕ} (h : (A-s)*D ≤ B*(R-s)) (hd : D ≤ B)
    (hs : s ≤ R) : A*D ≤ B*R := by
  calc
    A*D ≤ (A-s+s)*D := Nat.mul_le_mul_right _ (by omega)
    _ = (A-s)*D + s*D := by rw [add_mul]
    _ ≤ B*(R-s) + s*B := Nat.add_le_add h (Nat.mul_le_mul_left _ hd)
    _ = B*R := by rw [mul_comm s,← mul_add,Nat.sub_add_cancel hs]

variable [Module.Finite F E] [Finite E] [Finite F] [Finite (Sp ℓ)]

theorem extend_bound (hℓ : ℓ 1 = 1) (hw : W ≤ radical g)
    (hr : finrank F W < finrank F (radical g)) {k : ℕ}
    (h : count g W < Nat.card F ^ k) :
    ∃ U : Submodule F (E × E), U ≤ radical g ∧ finrank F U = finrank F W + 1 ∧
      Nat.card F ^ (2*finrank F E - finrank F W) * count g U <
        Nat.card F ^ (k + finrank F (radical g)) := by
  have hn : ¬ radical g ≤ W := fun h => hr.not_ge (Submodule.finrank_mono h)
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp (show ¬ (radical g : Set (E × E)) ⊆ W from hn)
  refine ⟨extendsBy W z,sup_le hw ((Submodule.span_singleton_le_iff_mem _ _).mpr hz),
    Submodule.finrank_sup_span_singleton hz',?_⟩
  have hstep := strip (incidence hℓ hw hz hz') (count_antitone le_sup_left)
    (Nat.pow_le_pow_right Nat.card_pos hr.le)
  rw [pow_add]
  exact lt_of_le_of_lt hstep (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos Nat.card_pos))

theorem first_frame (hℓ : ℓ 1 = 1) (hr : 0 < finrank F (radical g))
    (h : count g ⊥ < Nat.card F ^ (2*finrank F E)) :
    ∃ W : Submodule F (E × E), W ≤ radical g ∧ finrank F W = 1 ∧
      count g W < Nat.card F ^ finrank F (radical g) := by
  obtain ⟨W,hw,hf,hc⟩ := extend_bound hℓ bot_le (by simpa using hr) h
  rw [finrank_bot,Nat.sub_zero,pow_add] at hc
  exact ⟨W,hw,by simpa using hf,lt_of_mul_lt_mul_left' hc⟩

theorem second_frame (hℓ : ℓ 1 = 1) (hw : W ≤ radical g) (hf : finrank F W = 1)
    (hr : 1 < finrank F (radical g)) (h : count g W < Nat.card F ^ finrank F (radical g)) :
    ∃ U : Submodule F (E × E), U ≤ radical g ∧ finrank F U = 2 ∧
      finrank F (radical g) = finrank F E ∧ count g U < Nat.card F := by
  obtain ⟨U,hu,hu',hc⟩ := extend_bound hℓ hw (by omega) h
  rw [hf] at hc
  have he := (Nat.pow_lt_pow_iff_right (Finite.one_lt_card (α := F))).mp
    (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (positive hu)) hc)
  have hn := rank_half hℓ g
  have hrn : finrank F (radical g) = finrank F E := by omega
  refine ⟨U,hu,by omega,hrn,?_⟩
  rw [show finrank F (radical g) + finrank F (radical g) =
      2 * finrank F E - 1 + 1 by omega,pow_succ] at hc
  exact lt_of_mul_lt_mul_left' hc

theorem small_count (hℓ : ℓ 1 = 1) (hr : 0 < finrank F (radical g))
    (h : count g ⊥ < Nat.card F ^ (2*finrank F E)) :
    count g (radical g) < Nat.card F ∧
      (finrank F (radical g) = 1 ∨ finrank F (radical g) = 2 ∧ finrank F E = 2) := by
  obtain ⟨W,hw,hf,hc⟩ := first_frame hℓ hr h
  rcases eq_or_lt_of_le (show 1 ≤ finrank F (radical g) from hr) with he|he
  · rw [← he,pow_one] at hc
    exact ⟨lt_of_le_of_lt (count_antitone hw) hc,Or.inl he.symm⟩
  obtain ⟨U,hu,hu',hne,hb⟩ := second_frame hℓ hw hf he hc
  refine ⟨lt_of_le_of_lt (count_antitone hu) hb,Or.inr ?_⟩
  by_contra hn
  obtain ⟨D,hd,_,hc'⟩ := extend_bound hℓ hu (by omega)
    (k := 1) (by rwa [pow_one])
  have hlt := (Nat.pow_lt_pow_iff_right (Finite.one_lt_card (α := F))).mp
    (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (positive hd)) hc')
  omega

end GI.Height.OuterBudget.Symp.Recognize
