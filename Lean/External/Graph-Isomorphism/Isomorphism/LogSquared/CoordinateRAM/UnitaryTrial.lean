module

public import Isomorphism.LogSquared.CoordinateRAM.SymplecticTrial
public import Isomorphism.LogSquared.ModelRAM.Unitary

@[expose] public section

/-! # Use the half exponent of the trial field in the unitary branch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.FiniteAlgebra Module
open GI.LogSquared.Classical.Twist.Data
namespace Recognized

variable {T E X : Type} [Group T] [Field E] [DecidableEq E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} {Q : ProjectiveRight E J X}
    [DecidableEq T] {u : List T} (hJ : GI.Simple.inner T ≤ J)
    (D : Readout.Inputs Q) (hu : ∀ x, x ∈ u)
    {r : ℕ} (b : Basis (Fin r) E X)

def SuSource (B : Format) (n q : ℕ) (t : List (Fourth E (Dual E X))) : Prop :=
  let _ := fieldList B
  Readout.Certified hJ D hu b (suTable B.table n q)
    (Readout.rows B.table (Equiv.refl (Fin n))) t

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra E K]
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (hi : Absolute K Q (innerAction hJ)) (hd : 2 ≤ finrank E X)
    (c : CoverFacts) (main : GI.CFSG)
    (hv : D.vectors = List.ofFn b) (hf : D.forms = List.ofFn b.dualBasis)
include hv hf

theorem suAnswer (a : Answer u.length) (h : Ready hu a) (hp : (a.1.val.p : K) ≠ 0)
    (tag : a.2 = .su) :
    SuSource hJ D hu b (Format.ofTrial a.1) a.1.val.m (a.1.val.p^(a.1.val.a/2))
      (Readout.ready hJ hi hd D c main a h hp).val := by
  obtain ⟨j,t⟩ := a
  change t = .su at tag
  subst t
  let B := Format.ofTrial j
  let _ := fieldList B
  have : CharP B.K B.p := charP_of_card_eq_prime_pow
    (show Fintype.card B.K = B.p^B.a by
      rw [← Nat.card_eq_fintype_card]
      exact PowerCode.size B.p B.a)
  have he : B.a = (B.a / 2) * 2 := h.1.1
  have hf' : Nat.card B.K = (B.p^(B.a/2))^2 := by
    rw [← pow_mul,← he]
    exact PowerCode.size B.p B.a
  have ha : 1 ≤ B.a := j.fits.2.2.1
  have d : Decoded hu (suTable B.table j.val.m (B.p^(B.a/2))) := h.2.1.1
  exact Readout.suCertified (F := B.K) (p := B.p) (a := B.a/2) hJ hi hd hp D hu b hv hf
    c main B.table hf' (by omega) j.fits.1 _ d

end Recognized

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
