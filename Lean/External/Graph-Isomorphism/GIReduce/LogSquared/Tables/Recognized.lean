module

public import GIReduce.LogSquared.Tables.Basis

@[expose] public section

/-!
# Basis chains for each accepted classical tag

Recognition already supplies an explicit quotient map. The argument
needs no statement about multipliers or covering groups beyond this
surjection. In particular there is no extra covering-group premise.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open Matrix GI.Tables GI.LogSquared.Models
open scoped MatrixGroups

variable {G T F I : Type} [Group G] [Group T] [Field F] [DecidableEq F]
    [Fintype I] [DecidableEq I] {m n B E d : ℕ}

variable [Finite F] [DecidableEq T]
    (D : Listing T) (τ : RightAction T (Fin n)) (i : Fin n)

def fromTable [DecidableEq G] (u : G →* GL I F) (hu : Function.Injective u)
    (e : Fin m ≃ I) (w : CoverTable G) (hc : Checked D.elements w)
    (hb : Nat.card F ^ m ≤ B) (he : Nat.card T ≤ E) : Refinement τ i B E :=
  let h : Decoded D.all w := w.result_some hc D.all
  byBasis u hu e D ⟨w.rows,w.all⟩ h.readout h.onto τ i hb he

open _root_.CFSG.Open GI.Simple.ClassicalBridge
variable {b : Parameter}

def fromTag (s : CoverTable F) (t : Tag F b.m) (hc : Certified D.elements s b t)
    (hb : Nat.card F ^ b.m ≤ B) (he : Nat.card T ≤ E) : Refinement τ i B E := by
  cases t with
  | sl =>
    exact fromTable D τ i SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective
      (Equiv.refl (Fin b.m)) (special s b.m) hc hb he
  | sp =>
    have hw : Nat.card F ^ (b.m/2 + b.m/2) ≤ B :=
      (Nat.pow_le_pow_right Nat.card_pos (by omega : b.m/2+b.m/2 ≤ b.m)).trans hb
    exact fromTable D τ i (StatedSp (b.m/2) F).subtype (Subgroup.subtype_injective _)
      finSumFinEquiv.symm (spTable s (b.m/2)) hc hw he
  | su =>
    exact fromTable D τ i (StatedSU b.m (b.p^(b.a/2)) F).subtype (Subgroup.subtype_injective _)
      (Equiv.refl _) (suTable s b.m (b.p^(b.a/2))) hc hb he
  | quad A =>
    exact fromTable D τ i (matrixOmega (value A)).subtype (Subgroup.subtype_injective _)
      (Equiv.refl _) (orthogonalTable s A) hc hb he

open PowerCode

def recognized (a : GI.LogSquared.Models.Answer D.elements.length)
    (hc : Verified D.elements a.1 a.2) (hd : EmbedsSym d T) (hb : d^16 ≤ B)
    (he : Nat.card T ≤ E) : Refinement τ i B E := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := PowerCode.build a.1.val.p a.1.val.a
  exact fromTag D τ i (b := a.1.val) (elements a.1.val.p a.1.val.a) a.2
    hc.2.1 ((hc.2.2.vectors hd).trans hb) he

end GI.LogSquared.Star
