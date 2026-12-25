module

public import GIReduce.LogSquared.Tables.PairProject
public import GITheory.LogSquared.Polar.Quadratic
public import GITheory.LogSquared.Polar.Symplectic
public import GITheory.LogSquared.Polar.Unitary

@[expose] public section

/-!
# An executable choice for every verified classical group

The field order, the parity witnesses, and nondegeneracy come from
the same verified scan as the homomorphism onto the simple factor.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Polar GI.LogSquared.Models Module Matrix
open GI.LogSquared.Classical.Twist.Data
variable {F T I : Type} [Field F] [Group T] [Fintype I] [DecidableEq I]
    {n m r B E d : ℕ}

open _root_.CFSG.Open GI.Simple.ClassicalBridge
variable [Finite F] [DecidableEq F] [DecidableEq T] {b : Parameter}
    (D : Listing T) (τ : RightAction T (Fin n)) (i : Fin n)

def classify (s : CoverTable F) (t : Tag F b.m) (hb : Fits D.elements.length b)
    (hf : Nat.card F = b.p^b.a) (ht : Eligible b t) (hc : Certified D.elements s b t)
    (hs : Sizes T F b.m) (hd : EmbedsSym d T) (hw : d^32 ≤ B) (hn : B < n)
    (hr : 40008 ≤ r) (he : n^r ≤ E) : Refinement τ i B E := by
  have hm := hs.dimension
  have hv : (Nat.card F^b.m)^2 ≤ B :=
    (Nat.pow_le_pow_left (hs.vectors hd) 2).trans ((pow_mul d 16 2).ge.trans hw)
  cases t with
  | sl => exact projectSpecial s D τ i hc hv hn hr he
  | sp =>
    change b.m = 2*(b.m/2) at ht
    have heq : b.m/2+b.m/2 = b.m := by omega
    exact project (StatedSp (b.m/2) F) s finSumFinEquiv.symm D τ i
      symplectic_model (spTable s (b.m/2)) hc (by omega) (by rwa [heq]) hn hr he
  | su =>
    change b.a = (b.a/2)*2 at ht
    have ha := hb.2.2.1
    exact project (StatedSU b.m (b.p^(b.a/2)) F) s (Equiv.refl _) D τ i
      (frobenius_model (by omega) hb.2.1 (by omega) (by rw [← pow_mul,← ht,hf]))
      (suTable s b.m (b.p^(b.a/2))) hc (by omega) hv hn hr he
  | quad A =>
    exact project (matrixOmega (value A)) s (Equiv.refl _) D τ i
      (quadratic_model A ht (by omega)) (orthogonalTable s A) hc (by omega) hv hn hr he

open PowerCode

def verified (x : Found D) (hd : EmbedsSym d T) (hw : d^32 ≤ B) (hn : B < n)
    (hr : 40008 ≤ r) (he : n^r ≤ E) : Refinement τ i B E := by
  have : Fact x.val.1.val.p.Prime := ⟨x.val.1.fits.2.1⟩
  have : NeZero x.val.1.val.a := ⟨Nat.ne_of_gt x.val.1.fits.2.2.1⟩
  let _ := PowerCode.build x.val.1.val.p x.val.1.val.a
  exact classify (distinct D) τ i (b := x.val.1.val) (elements x.val.1.val.p x.val.1.val.a)
    x.val.2 x.val.1.fits (PowerCode.size _ _) x.property.1 x.property.2.1 x.property.2.2
    hd hw hn hr he

end GI.LogSquared.Star.Residual
