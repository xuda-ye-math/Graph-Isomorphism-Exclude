module

public import GIReduce.LogSquared.Coordinates.MatrixSearch

@[expose] public section

/-! # The selected matrix cover supplies the span and index bounds for its own reader -/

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

def projection := toInner (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center H))) hJ

def matrixReader : H →* (X ≃ₗ[E] X) := by
  have : Group.IsPerfect H := cover.perfect
  let _ : Fintype H := Fintype.ofList w.rows w.all
  exact reader (CentralSections.projective cover.split Q (projection hJ e)) w.all

omit [DecidableEq E] [DecidableEq F] in
include hi hd hp main flags hq hn hc in
theorem matrixBound :
    MatrixSearch.Bound (matrixReader (Q := Q) hJ cover e w) Q w.rows (rows s order)
      (projection hJ e) := by
  have : Group.IsPerfect H := cover.perfect
  let _ : Fintype H := Fintype.ofList w.rows w.all
  have : FaithfulSMul H (I → F) := natural_faithful H
  have dim := (Fintype.card_congr order).trans (Fintype.card_fin n)
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have vol : Fintype.card (I → F) ≤ q^(2*n) := by
    rw [Fintype.card_fun,dim,← Nat.card_eq_fintype_card,pow_mul]
    exact Nat.pow_le_pow_left hc _
  let f := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center H))
  have he : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hτ := reader_spec (CentralSections.projective cover.split Q (toInner f hJ)) w.all
  obtain ⟨a,ha,flag⟩ := flags
  obtain ⟨hr,hdim⟩ := flag.search_bound cover.split hp hq ha hn Fintype.one_lt_card
    vol Q _ (inner_pull hi he) hd _ hτ
  have hA := natural_volume hq vol (t := 1) (by decide) (by rw [Nat.mul_one]; exact hdim)
  exact ⟨hτ,hr,w.all,full s order,by omega,index_budget f hJ main.outer_order he hA⟩

end Readout

end GI.LogSquared.Coordinates.Native
end
