module

public import Isomorphism.LogSquared.CoordinateRAM.TrialBasis

@[expose] public section

/-! # Relate the trial answer and the exact two-coordinate shift used by the scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.FiniteAlgebra Module

namespace Recognized

variable {T E X : Type} [Group T] [Field E] [DecidableEq E]
    [AddCommGroup X] [Module E X] {J : Subgroup (MulAut T)} {Q : ProjectiveRight E J X}
    [DecidableEq T] {u : List T} (hJ : GI.Simple.inner T ≤ J)
    (D : Readout.Inputs Q) (c : CoverFacts) (hu : ∀ x, x ∈ u)

def Seed (B : Format) (m : ℕ) (x : Dual E X) : Prop :=
  let _ := fieldList B
  let _ := scalars B
  ∃ n, n+2 = m ∧ ∃ hn : 5 ≤ n+2, ∃ e : Decoded hu (special B.table (n+2)),
    x = Readout.linearSeed (F := B.K) (n := n) hJ D c hn e.winner
      (special B.table (n+2)) (constant B)

theorem fromSize (B : Format) (m : ℕ) (hm : 20 ≤ m)
    (h : Decoded hu (special B.table m)) :
    let _ := fieldList B
    let _ := scalars B
    Seed hJ D c hu B m (Readout.seedAt (F := B.K) (n := m) hJ D c hm h.winner
      (special B.table m) (constant B)) := by
  match m with
  | 0 | 1 => omega
  | n+2 => exact ⟨n,rfl,by omega,h,rfl⟩

theorem fromAnswer (a : Answer u.length) (h : Ready hu a) (tag : a.2 = .sl) :
    Seed hJ D c hu (Format.ofTrial a.1) a.1.val.m (Readout.readySeed hJ D c a h) := by
  obtain ⟨b,t⟩ := a
  change t = .sl at tag
  subst t
  have he : Decoded hu (special (Format.ofTrial b).table b.val.m) := h.2.1.1
  exact fromSize hJ D c hu (Format.ofTrial b) b.val.m b.fits.1 he

end Recognized

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
