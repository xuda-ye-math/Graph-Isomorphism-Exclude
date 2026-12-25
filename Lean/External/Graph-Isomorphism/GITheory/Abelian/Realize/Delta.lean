module

public import GITheory.Group.Height.Price
public import GITheory.Group.Simple.Alternating.Outer
public import GITheory.Table.Label.Decode

@[expose] public section

/-!
# The two exact simple domains

A domain stores the numbering of the group in the regular case
or an actual isomorphism to the alternating group in natural degree
at least seven. Automorphisms in the latter case are decoded by
the fixed-letter test for three-cycles.
-/

namespace GI.Abelian.Realize

open Equiv GI.Height GI.Simple GI.Tables.Label.Decode

inductive Delta (T : Type) [Group T] where
  | regular {n : ℕ} (e : T ≃ Fin n) (h : ¬ NaturalAlternating T)
  | natural {v : ℕ} (hv : 7 ≤ v) (e : T ≃* Alt v)

namespace Delta

variable {T : Type} [Group T] (z : Delta T)

def degree : Delta T → ℕ
  | .regular (n := n) _ _ => n
  | .natural (v := v) _ _ => v

def action : (u : Delta T) → MulAut T →* Perm (Fin u.degree)
  | .regular e _ => e.permCongrHom.toMonoidHom.comp (MulAut.toPerm _)
  | .natural hv e => (decode hv).comp (MulAut.congr e).toMonoidHom

theorem faithful : Function.Injective z.action := by
  cases z with
  | regular e _ =>
    exact e.permCongrHom.injective.comp (fun _ _ he => MulEquiv.ext fun g =>
      DFunLike.congr_fun he g)
  | natural hv e =>
    exact (show Function.Injective (decode hv) from
      Function.LeftInverse.injective (g := MulAut.conjNormal) (right hv)).comp
      (MulAut.congr e).injective

theorem positive : 0 < z.degree := by
  cases z with
  | regular e _ => exact (e 1).isLt.trans_le' (Nat.zero_le _)
  | natural hv _ => exact lt_of_lt_of_le (by decide : 0 < 7) hv

theorem natural_degree {v : ℕ} (hv : 7 ≤ v) (f : T ≃* Alt v) : z.degree = v := by
  cases z with
  | regular _ h => exact (h ⟨v,hv,⟨f⟩⟩).elim
  | natural hu e => exact (letters_eq (by omega) e).symm.trans (letters_eq (by omega) f)

theorem regular_degree (h : ¬ NaturalAlternating T) : z.degree = Nat.card T := by
  cases z with
  | regular e _ => exact (Nat.card_fin _).symm.trans (Nat.card_congr e.symm)
  | natural hu e => exact (h ⟨_,hu,⟨e⟩⟩).elim

theorem exact_natural (h : NaturalAlternating T) :
    ∃ hv : 7 ≤ z.degree, ∃ e : T ≃* Alt z.degree,
      z.action = (decode hv).comp (MulAut.congr e).toMonoidHom ∧
      ∀ t, z.action (MulAut.conj t) = (e t).val := by
  cases z with
  | regular _ hn => exact (hn h).elim
  | natural hv e =>
    refine ⟨hv,e,rfl,fun t => ?_⟩
    have he : MulAut.congr e (MulAut.conj t) = MulAut.conj (e t) := by
      apply MulEquiv.ext
      intro b
      simp [MulAut.congr_apply,MulAut.conj_apply]
    change decode hv (MulAut.congr e (MulAut.conj t)) = (e t).val
    rw [he,← MulAut.conjNormal_val,decode_conj]

theorem exact_regular (h : ¬ NaturalAlternating T) :
    ∃ e : T ≃ Fin z.degree, ∀ u : MulAut T, ∀ t, z.action u (e t) = e (u t) := by
  cases z with
  | natural hv e => exact (h ⟨_,hv,⟨e⟩⟩).elim
  | regular e _ =>
    refine ⟨e,fun u t => ?_⟩
    change e (u (e.symm (e t))) = e (u t)
    rw [e.symm_apply_apply]

end Delta
end GI.Abelian.Realize
