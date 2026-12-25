module

public import GIReduce.LogSquared.Coordinates.ScanRows

@[expose] public section

/-! # Only the first nonzero vector of the linear scan is needed before orbit expansion -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Models GI.FiniteAlgebra Module
open Matrix GI.ClassicalGroup
open _root_.CFSG.Open GI.Simple.ClassicalBridge
open scoped MatrixGroups

namespace Readout

variable {T E X : Type} [Group T] [Field E] [DecidableEq E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} (Q : ProjectiveRight E J X)
variable {K : Type} [Field K] [Algebra E K]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {Q} (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) (hp : (p : K) ≠ 0)
    (D : Inputs Q)

open TensorIndex
def linearSeed (D : Inputs Q) (c : CoverFacts) (hn : 5 ≤ n+2)
    (e : PSL(n+2,F) ≃* T) (w : CoverTable SL(n+2,F)) (l : Dual (ZMod p) F) : Dual E X :=
  let hs : CentralSections.{0} SL(n+2,F) := c.sl (F := F) (n := n) (by omega)
  let _ := formEq D.spans
  let _ := perfect_cover F (show 1 ≤ n by omega)
  let q := dualAction (Q.comap (forgetName e J))
  let split : Splits q (innerMap (rename_inner e hJ)) := hs.projective _ _
  (vector l (labels n) (reader split w.all) D.forms).getD 0

variable (c : CoverFacts) (hn : 5 ≤ n+2)
    (e : PSL(n+2,F) ≃* T) (w : CoverTable SL(n+2,F)) (l : Dual (ZMod p) F)

theorem linear_seed (hl : l 1 = 1) :
    FromSeed Q D.generators (linearSeed hJ D c hn e w l) ((finrank E X)^42)
      (linear hJ hi hd hp D c hn e w l hl).val := by
  have hs : CentralSections.{0} SL(n+2,F) := c.sl (F := F) (n := n) (by omega)
  have hi' : InnerIrreducible (Q.comap (forgetName e J)) (innerMap (rename_inner e hJ)) :=
    (inner_pull (absolute_rename e hJ hi) (LinearRoot.proj_surj (ι := Fin (n+2)) (F := F))).inner
  obtain ⟨x,t,he,hx,ht,_⟩ := covectors_spec (by omega) (prime_ne (E := E) p hp) hd hi'
    (hs.projective _ _) w.all hl (labels n) D.spans D.separates (renameGenerators_top e D.generates)
  have rows := scanRows (by omega) (hs.projective _ _) w l D.spans D.forms
    (renameGenerators e D.generators) hx he
  rw [original] at rows
  have seed : linearSeed hJ D c hn e w l = x := by
    unfold covectors construct at he
    obtain ⟨y,hy,he'⟩ := Option.map_eq_some_iff.mp he
    have ex := (Prod.mk.inj he').1
    exact (congrArg (fun a => Option.getD a 0) hy).trans ex
  rw [seed]
  refine ⟨hx,rows.symm ▸ ht.1,?_⟩
  rw [rows]
  unfold linear found
  dsimp only
  rw [he]
  rfl

end Readout
end GI.LogSquared.Coordinates.Native
end
