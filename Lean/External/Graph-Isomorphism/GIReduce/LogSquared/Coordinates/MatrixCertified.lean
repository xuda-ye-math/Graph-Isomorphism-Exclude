module

public import GIReduce.LogSquared.Coordinates.MatrixCertificate
public import GITheory.LogSquared.Models.MatrixCover

@[expose] public section

/-! # Identify the computed list with the output of the winning comparison -/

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

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra E K]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime]
    {Q} (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) (hp : (p : K) ≠ 0)
    (D : Inputs Q)
variable [Finite T] [IsSimpleGroup T]

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (GL I F)}
    [DecidableEq H] {q : ℕ} (main : GI.CFSG) (cover : CatalogCover H)
    (flags : ∃ a, a ≤ 4 ∧ Ladder.{0} (I → F) p q a (MonoidHom.id H) n)
    (hq : 0 < q) (hn : 20 ≤ n) (order : I ≃ Fin n) (hc : Nat.card F ≤ q^2)
    (e : Central H ≃* T) (w : CoverTable H) (s : CoverTable F)

variable [DecidableEq T] {u : List T} (hu : ∀ x, x ∈ u)
    {r : ℕ} (b : Basis (Fin r) E X)

def Certified {G A : Type} [Group G] [DecidableEq G] [Fintype A] [DecidableEq A]
    [MulAction G A] (w : CoverTable G) (l : List A) (t : List (Fourth E (Dual E X))) : Prop :=
  ∃ d : Decoded hu w, ∃ perfect : Group.IsPerfect G,
    let _ := perfect
    let _ : Fintype G := Fintype.ofList w.rows w.all
    ∃ split : Splits Q (toInner d.readout hJ),
      let τ := reader split w.all
      MatrixSearch.Bound τ Q w.rows l (toInner d.readout hJ) ∧
      t = MatrixSearch.result b τ Q w.rows l D.generators

variable (hv : D.vectors = List.ofFn b) (hf : D.forms = List.ofFn b.dualBasis)
include hv hf

theorem viaCertified (d : Decoded hu w) :
    Certified hJ D hu b w (rows s order)
      (viaMatrix hJ hi hd hp D main cover flags hq hn order hc d.winner w s).val := by
  refine ⟨d,cover.perfect,CentralSections.projective cover.split Q (toInner d.readout hJ),
    matrixBound hJ hi hd hp main cover flags hq hn order hc d.winner w s,?_⟩
  obtain ⟨v,f,g,hv',hf',hg⟩ := D
  change v = _ at hv
  change f = _ at hf
  subst v f
  rfl

end Readout

end GI.LogSquared.Coordinates.Native
end
