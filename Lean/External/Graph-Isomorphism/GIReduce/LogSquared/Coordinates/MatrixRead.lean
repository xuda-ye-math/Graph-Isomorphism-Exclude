module

public import GIReduce.LogSquared.Coordinates.LinearAt

@[expose] public section

/-! # The ordered list produced by a symplectic or unitary cover -/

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

section
variable {F I : Type} {n : ℕ} (w : CoverTable F) (e : I ≃ Fin n)

def rows := (tuples w.rows n).map (fun a => a ∘ e)

theorem full (x : I → F) : x ∈ rows w e := by
  refine List.mem_map.mpr ⟨x ∘ e.symm,tuples_all w.all n _,?_⟩
  exact funext fun i => congrArg x (e.symm_apply_apply i)

end

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra E K]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime]
    {Q} (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) (hp : (p : K) ≠ 0)
    (D : Inputs Q)
variable [Finite T] [IsSimpleGroup T]

def viaMatrix {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (GL I F)}
    [DecidableEq H] {q : ℕ} (main : GI.CFSG) (cover : CatalogCover H)
    (flags : ∃ a, a ≤ 4 ∧ Ladder.{0} (I → F) p q a (MonoidHom.id H) n)
    (hq : 0 < q) (hn : 20 ≤ n) (order : I ≃ Fin n) (hc : Nat.card F ≤ q^2)
    (e : Central H ≃* T) (w : CoverTable H) (s : CoverTable F) : Output Q := by
  have : Group.IsPerfect H := cover.perfect
  let _ : Fintype H := Fintype.ofList w.rows w.all
  let f := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center H))
  have he : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hl : Lists (A := I → F) (reader (CentralSections.projective cover.split Q (toInner f hJ)) w.all)
      Q w.rows := by
    obtain ⟨a,ha,flag⟩ := flags
    exact matrix_list H main flag cover.split hp hq ha hn
      ((Fintype.card_congr order).trans (Fintype.card_fin n)) hc f he hJ Q
      (inner_pull hi he) hd w.all
  exact ⟨_,matrix_readout (A := I → F) (Lists.fourth (A := I → F) hl) (full s order)
    D.spans D.separates D.generates⟩

end Readout

end GI.LogSquared.Coordinates.Native
end
