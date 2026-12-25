module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Transport
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Choosing one label size compatibly across slots

The least admissible size is independent of the original search
and of the numbering of the letters. Admissibility requires the
joint budget and at least one proper quotient kernel.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating

open GI.FiniteAlgebra Module Equiv

structure Slot (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  Ω : Type
  [finite : Fintype Ω]
  [dec : DecidableEq Ω]
  large : 6 ≤ Nat.card Ω
  dim : Module.Finite F V
  nontrivial : Nontrivial V
  ρ : ProjectiveRight F (alternatingGroup Ω) V
  simple : ∀ U : Submodule F V, (∀ g, ∀ v ∈ U, ρ.act g v ∈ U) → U = ⊥ ∨ U = ⊤

attribute [instance] Slot.finite Slot.dec

namespace Slot

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W] (S : Slot F V) (T : Slot F W)

def eligible (t : ℕ) : Prop :=
  (t = Nat.card S.Ω ∨ t + 5 ≤ Nat.card S.Ω) ∧
    2^t * (Nat.card S.Ω).choose t ≤ (finrank F V)^32 ∧
    ∃ B : Finset S.Ω, B.card = t ∧ ∃ v : V, v ∉ kernel S.ρ B

theorem exists_size : ∃ t, S.eligible t := by
  have := S.dim
  have := S.nontrivial
  obtain ⟨B,hb,hc,φ,hφ,hl⟩ := short S.ρ S.large
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hφ
  exact ⟨B.card,hb,hc,B,rfl,v,fun h => hv (h φ hl)⟩

open scoped Classical in
def width := Nat.find S.exists_size

theorem chosen : S.eligible S.width := by
  classical
  exact Nat.find_spec S.exists_size

theorem width_le : S.width ≤ Nat.card S.Ω := by
  have := S.chosen.1
  omega

abbrev Label := ↥(Finset.univ.powersetCard S.width : Finset (Finset S.Ω))

theorem card (B : S.Label) : B.val.card = S.width :=
  (Finset.mem_powersetCard.mp B.property).2

theorem label_count : Fintype.card S.Label = (Nat.card S.Ω).choose S.width := by
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Nat.card_eq_fintype_card]

theorem cost : 2^S.width * Fintype.card S.Label ≤ (finrank F V)^32 := by
  rw [S.label_count]
  exact S.chosen.2.1

theorem count : Fintype.card S.Label ≤ (finrank F V)^32 :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans S.cost

theorem retained (B : S.Label) : 2^B.val.card ≤ (finrank F V)^32 := by
  rw [S.card B]
  exact (Nat.le_mul_of_pos_right _ (Nat.choose_pos S.width_le)).trans S.chosen.2.1

variable {e : S.Ω ≃ T.Ω} {E : V ≃ₗ[F] W} (h : Intertwines S.ρ T.ρ e E)

include h in
theorem eligible_move {t : ℕ} (ht : S.eligible t) : T.eligible t := by
  obtain ⟨hs,hc,B,hb,v,hv⟩ := ht
  rw [Nat.card_congr e] at hs hc
  rw [E.finrank_eq] at hc
  exact ⟨hs,hc,B.map e.toEmbedding,(Finset.card_map _).trans hb,E v,
    mt (h.mem_iff B v).mp hv⟩

include h in
theorem width_move : S.width = T.width := by
  classical
  exact le_antisymm (Nat.find_min' S.exists_size (T.eligible_move S h.symm T.chosen))
    (Nat.find_min' T.exists_size (S.eligible_move T h S.chosen))

def move (_h : Intertwines S.ρ T.ρ e E) (B : S.Label) : T.Label :=
  ⟨B.val.map e.toEmbedding,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    by rw [Finset.card_map,S.card B,S.width_move T _h]⟩⟩

theorem move_val (B : S.Label) : (S.move T h B).val = B.val.map e.toEmbedding := rfl

end Slot
end GI.Vector.Coordinates.Alternating
