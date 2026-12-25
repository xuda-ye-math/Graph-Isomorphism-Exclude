module

public import GITheory.Group.Height.Outer.Geck.Mixed.Paths

@[expose] public section

/-!
# Mixed relations over the integers

Geck's positive and negative generators for distinct simple roots
commute for every finite reduced integral root pairing.
-/

namespace GI.Geck.Bruhat

open RootPairing RootPairing.GeckConstruction Mixed
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
  {i j : b.support}

theorem lie_e_f_ne (hij : i ≠ j) : ⁅e i,f j⁆ = 0 := by
  classical
  let := P.indexNeg
  have hcol (x : b.support ⊕ ι) : ⁅e i,f j⁆ *ᵥ Pi.single x 1 = 0 := by
    rcases x with r | k
    · exact cartan_column hij r
    rcases eq_or_ne k j with rfl | hkj
    · exact simple_column hij
    rcases eq_or_ne k (-i) with rfl | hki
    · exact opposite_column hij
    exact ordinary_column hij hkj (by simpa [root_eq_neg_iff] using hki)
  ext r s
  simpa using congrFun (hcol s) r

end GI.Geck.Bruhat
