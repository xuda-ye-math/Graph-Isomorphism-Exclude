module

public import Isomorphism.LogSquared.CoordinateRAM.DecodedPolar
public import Isomorphism.LogSquared.CoordinateRAM.IsometriesInstalled

@[expose] public section

/-! # Recover the selected quadratic form and the exact seed from its marker -/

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

open TensorIndex
def QuadSource (B : Format) (n : ℕ) (mark : Bits) (t : List (Fourth E (Dual E X))) : Prop :=
  let _ := fieldList B
  let _ := scalars B
  ∃ A : Matrix (Fin n) (Fin n) B.K, mark.drop 2 = B.matrix A ∧
    ∃ hr : PolarPlay.nonsingular (quadratic A),
    ∃ e : Decoded hu (ModelPlay.omegaGroup B A).table,
      FromSeed Q D.generators (Readout.polarSeed hJ D A hr e.winner B.table (constant B))
        ((finrank E X)^(48+2*GI.CFSG.Scale.outerPower)) t

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra E K]
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (hi : Absolute K Q (innerAction hJ)) (hd : 2 ≤ finrank E X)
    (c : CoverFacts) (main : GI.CFSG)

theorem quadAnswer (a : Answer u.length) (h : Ready hu a) (hp : (a.1.val.p : K) ≠ 0)
    (fst : TensorPlay.firstBit (markOf a) = true) (snd : TensorPlay.nextBit (markOf a) = true) :
    QuadSource hJ D hu (Format.ofTrial a.1) a.1.val.m (markOf a)
      (Readout.ready hJ hi hd D c main a h hp).val := by
  obtain ⟨j,t⟩ := a
  cases t with
  | sl | sp | su => contradiction
  | quad A =>
    let B := Format.ofTrial j
    let _ := fieldList B
    let _ := scalars B
    have hr : PolarPlay.nonsingular (quadratic (F := B.K) A) := h.1.1
    have e : Decoded hu (ModelPlay.omegaGroup B A).table := h.2.1.1
    refine ⟨A,rfl,hr,e,?_⟩
    exact Readout.polar_seed (F := B.K) (p := B.p) hJ hi hd hp D main A j.fits.1 hr
      e.winner B.table (constant B) (Readout.normalized B.p B.a)

end Recognized

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
