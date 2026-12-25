module

public import GITheory.LogSquared.Models.Cross

@[expose] public section

/-!
# Symplectic and unitary actions on the selected quotient
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open _root_.CFSG.Open GI.Simple.ClassicalBridge

variable [Finite T] [IsSimpleGroup T] [Fintype F] [DecidableEq F]
    {p n r : ℕ} [hp : Fact p.Prime]

theorem isometry_cross {I : Type} [Fintype I] [DecidableEq I]
    {H : Subgroup (GL I F)} [DecidableEq H] {a q : ℕ}
    (main : GI.CFSG) (cover : CatalogCover H)
    (flag : Ladder.{0} (I → F) p q a (MonoidHom.id H) n)
    (hq : 0 < q) (ha : a ≤ 4) (hn : 20 ≤ n)
    (hi : Fintype.card I = n) (hc : Nat.card F ≤ q^2)
    (e : Central H ≃* T) (w : CoverTable H) : CrossLines T p := by
  have : Group.IsPerfect H := cover.perfect
  let _ : Fintype H := Fintype.ofList w.rows w.all
  let f := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center H))
  have he : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective _)
  intro E K X _ _ _ _ _ _ _ _ J hJ Q hK hir hd v hv forms hf s hg
  have hl : Lists (A := I → F) (reader (CentralSections.projective cover.split Q (toInner f hJ)) w.all)
      Q w.rows := matrix_list H main flag cover.split hK hq ha hn hi hc
    f he hJ Q (inner_pull hir he) hd w.all
  exact matrix_output (A := I → F) (Lists.fourth (A := I → F) hl) hv hf hg

variable [CharP F p]

theorem symplectic_cross (c : CoverFacts) (main : GI.CFSG)
    (hF : Nat.card F = p^r) (hr : 1 ≤ r) (hn : 10 ≤ n)
    (e : Central (StatedSp n F) ≃* T) (w : CoverTable (StatedSp n F)) : CrossLines T p := by
  have hq : 0 < p^r := pow_pos hp.out.pos r
  have hc : Nat.card F ≤ (p^r)^2 := by rw [hF,sq]; exact Nat.le_mul_of_pos_right _ hq
  obtain ⟨a,ha,flag⟩ := c.sp_ladder hF hr hn
  exact isometry_cross main (c.sp hF hr (by omega)) flag hq ha (by omega)
    (by simp [two_mul]) hc e w

theorem unitary_cross (c : CoverFacts) (main : GI.CFSG)
    (hF : Nat.card F = (p^r)^2) (hr : 1 ≤ r) (hn : 20 ≤ n)
    (e : Central (StatedSU n (p^r) F) ≃* T) (w : CoverTable (StatedSU n (p^r) F)) :
    CrossLines T p := by
  have flag := Twist.Data.Unitary.ladder (fun j hj => c.su (n := j) hF hr hj) hF hr
    (show 16 ≤ n by omega)
  exact isometry_cross main (c.su hF hr (by omega)) flag (pow_pos hp.out.pos r)
    (by decide) hn (Fintype.card_fin n) hF.le e w

end GI.LogSquared.Models

