module

public import Isomorphism.LogSquared.CoordinateRAM.CertifiedResult
public import Isomorphism.LogSquared.CoordinateRAM.TrialBasis
public import Isomorphism.LogSquared.ModelRAM.Symplectic

@[expose] public section

/-! # Identify the symplectic branch of a successful tagged answer -/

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

def SpSource (B : Format) (n : ℕ) (t : List (Fourth E (Dual E X))) : Prop :=
  let _ := fieldList B
  Readout.Certified hJ D hu b (spTable B.table n)
    (Readout.rows B.table (finSumFinEquiv (m := n) (n := n))) t

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra E K]
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (hi : Absolute K Q (innerAction hJ)) (hd : 2 ≤ finrank E X)
    (c : CoverFacts) (main : GI.CFSG)
    (hv : D.vectors = List.ofFn b) (hf : D.forms = List.ofFn b.dualBasis)
include hv hf

theorem spAnswer (a : Answer u.length) (h : Ready hu a) (hp : (a.1.val.p : K) ≠ 0)
    (tag : a.2 = .sp) :
    SpSource hJ D hu b (Format.ofTrial a.1) (a.1.val.m / 2)
      (Readout.ready hJ hi hd D c main a h hp).val := by
  obtain ⟨j,t⟩ := a
  change t = .sp at tag
  subst t
  let B := Format.ofTrial j
  let _ := fieldList B
  have : CharP B.K B.p := charP_of_card_eq_prime_pow
    (show Fintype.card B.K = B.p^B.a by
      rw [← Nat.card_eq_fintype_card]
      exact PowerCode.size B.p B.a)
  have hm : 10 ≤ j.val.m / 2 := by have := j.fits.1; omega
  have d : Decoded hu (spTable B.table (j.val.m / 2)) := h.2.1.1
  exact Readout.spCertified (F := B.K) (p := B.p) (a := B.a) hJ hi hd hp D hu b hv hf
    c main B.table (PowerCode.size B.p B.a) j.fits.2.2.1 hm _ d

end Recognized

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
