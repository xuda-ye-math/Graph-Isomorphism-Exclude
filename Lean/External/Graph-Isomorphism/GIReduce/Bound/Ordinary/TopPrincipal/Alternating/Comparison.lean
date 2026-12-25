module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Formal
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Decode

@[expose] public section

/-!
# Reading a formal action on a uniform coordinate space

The optional quotient and the concrete alternating quotient have
identical kernels. Conjugate along the unique isomorphism commuting
with the projections to compare the formal action with an actual lift.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.Vector.Affine.Frame GI.Vector.Source.Atoms Equiv

variable {F H U W : Type} [Field F] [Group H] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W]

namespace Normalized

def reframe (R : Normalized F H W) (e : U ≃ₗ[F] W) : Normalized F H U where
  act g := (e.trans (R.act g)).trans e.symm
  one v := by simp only [LinearEquiv.trans_apply,R.one,e.symm_apply_apply]
  act_mul g k := by
    obtain ⟨c,hc⟩ := R.act_mul g k
    exact ⟨c,fun v => by
      simp only [LinearEquiv.trans_apply,hc,map_smul,e.apply_symm_apply]⟩

theorem reframe_apply (R : Normalized F H W) (e : U ≃ₗ[F] W) (g : H) (v : U) :
    e ((R.reframe e).act g v) = R.act g (e v) :=
  e.apply_symm_apply _

theorem reframe_factor (R : Normalized F H W) (e : U ≃ₗ[F] W) (g : H)
    {T : Type} (u v : T → U)
    (h : ∃ c : Fˣ, ∀ t, R.act g (e (u t)) = (c : F) • e (v t)) :
    ∃ c : Fˣ, ∀ t, v t = (c : F) • (R.reframe e).act g (u t) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c⁻¹,fun t => e.injective ?_⟩
  rw [map_smul,R.reframe_apply,hc,← mul_smul,← Units.val_mul,inv_mul_cancel,
    Units.val_one,one_smul]

end Normalized

namespace Optional

open Alternating.Slot

variable {P : Prop} {S : P → Alternating.Slot F U}
    (D : Optional P S) (h : P) (a : Fin 4 → D.pieces.I)
    {J : Subgroup (Perm (S h).Ω)} (L : (S h).Extension J)
    (s : formal (sets (D.selected h a)) J → stabilizer (sets (D.selected h a)) J)
    (hs : Function.RightInverse s (toFormal (sets (D.selected h a)) J))

def atomicAction :
    Normalized F (formal (sets (D.selected h a)) J) (D.pieces.four.W a) :=
  (L.formalAction (D.selected h a) s hs).reframe (D.fourEquiv h a)

theorem atomic_factor (g : stabilizer (sets (D.selected h a)) J)
    (e : U ≃ₗ[F] U)
    (he : ∃ d : Fˣ, ∀ v, L.τ.act (original (D.selected h a) J g) v = (d : F) • e v) :
    ∃ c : Fˣ, ∀ v, D.pieces.four.q a (fourth F e v) =
      (c : F) • (D.atomicAction h a L s hs).act (toFormal _ _ g) (D.pieces.four.q a v) := by
  apply Normalized.reframe_factor _ _ _ (D.pieces.four.q a)
    (fun v => D.pieces.four.q a (fourth F e v))
  simp only [D.fourEquiv_eq]
  exact L.formal_factor _ s hs g e he

def plainAction (hn : ¬P) (R : Normalized F H (FourthPower.Space F U)) :
    Normalized F H (D.pieces.four.W a) :=
  R.reframe (D.uncompressed a hn)

theorem plain_factor (hn : ¬P) (R : Normalized F H (FourthPower.Space F U)) (g : H)
    (e : U ≃ₗ[F] U)
    (he : ∃ d : Fˣ, ∀ v, R.act g v = (d : F) • fourth F e v) :
    ∃ c : Fˣ, ∀ v, D.pieces.four.q a (fourth F e v) =
      (c : F) • (D.plainAction a hn R).act g (D.pieces.four.q a v) := by
  apply Normalized.reframe_factor _ _ _ (D.pieces.four.q a)
    (fun v => D.pieces.four.q a (fourth F e v))
  simp only [D.uncompressed_eq]
  exact he

end Optional
end GI.Vector.Coordinates
