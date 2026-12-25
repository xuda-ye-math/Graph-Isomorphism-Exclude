module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Slot
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Tensor
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# Equivariant families of alternating quotients

Simplicity makes the common kernel zero. Each quotient is the
ordinary quotient by its canonical kernel. A projective intertwiner
of the original slots transports the kernels with no scalar choices.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating.Slot

open Module Equiv

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W] (S : Slot F V) (T : Slot F W)

def common : Submodule F V := ⨅ B : S.Label, kernel S.ρ B.val

theorem common_stable (g : alternatingGroup S.Ω) (v : V) (hv : v ∈ S.common) :
    S.ρ.act g v ∈ S.common := by
  refine (Submodule.mem_iInf _).mpr fun B => ?_
  let C : S.Label := ⟨B.val.map g.val.toEmbedding,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,by rw [Finset.card_map,S.card B]⟩⟩
  have he : C.val.map g.val.symm.toEmbedding = B.val := by
    ext x
    simp [C]
  rw [← he]
  exact (inner S.ρ g).carry _ ((Submodule.mem_iInf _).mp hv C)

theorem common_eq_bot : S.common = ⊥ := by
  refine (S.simple S.common S.common_stable).resolve_right fun h => ?_
  obtain ⟨B,hB,v,hv⟩ := S.chosen.2.2
  have hx : v ∈ S.common := by rw [h]; exact Submodule.mem_top
  exact hv ((Submodule.mem_iInf _).mp hx ⟨B,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hB⟩⟩)

abbrev pieces : Pieces F V where
  I := S.Label
  W B := V ⧸ kernel S.ρ B.val
  q B := (kernel S.ρ B.val).mkQ
  onto B := (kernel S.ρ B.val).mkQ_surjective
  joint := by
    intro v w he
    have hv : v - w ∈ S.common := by
      apply (Submodule.mem_iInf _).mpr
      intro B
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (kernel S.ρ B.val).mkQ (v-w) = 0
      rw [map_sub,sub_eq_zero]
      exact congrFun he B
    rw [S.common_eq_bot,Submodule.mem_bot,sub_eq_zero] at hv
    exact hv

theorem q_zero (B : S.Label) (v : V) : S.pieces.q B v = 0 ↔ v ∈ kernel S.ρ B.val :=
  Submodule.Quotient.mk_eq_zero _

theorem carry {e : S.Ω ≃ T.Ω} {E : V ≃ₗ[F] W} (h : Intertwines S.ρ T.ρ e E)
    (B : S.Label) (v : V) (hv : S.pieces.q B v = 0) :
    T.pieces.q (S.move T h B) (E v) = 0 :=
  (T.q_zero _ _).mpr (h.carry B.val ((S.q_zero _ _).mp hv))

theorem scalar (B : S.Label) (g : alternatingGroup S.Ω) (hg : g ∈ unused B.val) :
    ∃ c : Fˣ, ∀ v, S.pieces.q B (S.ρ.act g v) = (c : F) • S.pieces.q B v := by
  have := perfect B.val (by rw [S.card B]; exact S.chosen.1)
  obtain ⟨c,hc⟩ := scalar_mod S.ρ (unused B.val) g hg
  refine ⟨c,fun v => ?_⟩
  have he := (S.q_zero B _).mpr (hc v)
  rwa [map_sub,map_smul,sub_eq_zero] at he

end GI.Vector.Coordinates.Alternating.Slot
