module

public import GITheory.Algebra.Finite.LinearAction
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-!
# Bounding an interval of subspaces

If the endpoints have dimension difference at most `d`, every intermediate
space is obtained by adjoining at most `d` vectors from a fixed complement
of dimension at most `d`. This is only a counting argument. The transport
algorithm will explore orbits and never enumerate the full interval.
-/

namespace GI.FiniteAlgebra.Transport

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {d : ℕ} {L U H : Submodule K V}

theorem generators_of_le (hu : U ≤ H) (hd : finrank K H ≤ d) :
    ∃ f : Fin d → H, Submodule.span K (Set.range fun i => (f i : V)) = U := by
  let b := finBasis K U
  let f : Fin d → H := fun i =>
    if h : i.val < finrank K U then ⟨b ⟨i.val,h⟩,hu (b ⟨i.val,h⟩).property⟩ else 0
  refine ⟨f, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    dsimp only [f]
    split
    · rename_i h
      exact (b ⟨i.val,h⟩).property
    · exact U.zero_mem
  · have he : (Submodule.span K (Set.range b)).map U.subtype = U := by
      rw [b.span_eq, Submodule.map_subtype_top]
    rw [Submodule.map_span] at he
    apply he.ge.trans
    apply Submodule.span_mono
    rintro _ ⟨v, ⟨i, rfl⟩, rfl⟩
    let j : Fin d := ⟨i.val, lt_of_lt_of_le i.isLt ((Submodule.finrank_mono hu).trans hd)⟩
    exact ⟨j, by simp only [f, j, dite_eq_left i.isLt]; rfl⟩

theorem interval_card [Finite K] (hl : L ≤ H) (hd : finrank K H ≤ finrank K L + d)
    (s : Finset (Submodule K V)) (hs : ∀ U ∈ s, L ≤ U ∧ U ≤ H) :
    s.card ≤ Nat.card K ^ (d*d) := by
  classical
  obtain ⟨C, hc⟩ := L.exists_isCompl
  let P := C ⊓ H
  have he (U : Submodule K V) (hu : L ≤ U) : L ⊔ (C ⊓ U) = U := by
    rw [← sup_inf_assoc_of_le C hu, hc.sup_eq_top, top_inf_eq]
  have hp : finrank K P ≤ d := by
    have h := L.finrank_sup_add_finrank_inf_eq P
    rw [show L ⊔ P = H from he H hl, show L ⊓ P = ⊥ by
      rw [show P = C ⊓ H from rfl, ← inf_assoc, hc.inf_eq_bot, bot_inf_eq], finrank_bot] at h
    omega
  let f : (Fin d → P) → Submodule K V :=
    fun b => L ⊔ Submodule.span K (Set.range fun i => (b i : V))
  have : Finite P := Module.finite_of_finite K
  let := Fintype.ofFinite (Fin d → P)
  have hsub : s ⊆ Finset.univ.image f := by
    intro U hu
    obtain ⟨h₁,h₂⟩ := hs U hu
    obtain ⟨b,hb⟩ := generators_of_le (inf_le_inf_left C h₂) hp
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
      (congrArg (L ⊔ ·) hb).trans (he U h₁)⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_image_le).trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_fun,
    Nat.card_fin, Module.natCard_eq_pow_finrank (K := K), ← pow_mul]
  exact Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul_right d hp)

end GI.FiniteAlgebra.Transport
