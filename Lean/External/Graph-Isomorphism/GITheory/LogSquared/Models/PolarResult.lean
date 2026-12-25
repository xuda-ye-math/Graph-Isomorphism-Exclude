module

public import GITheory.LogSquared.Models.ScalarCenter
public import GITheory.LogSquared.Models.InnerAction
public import GITheory.LogSquared.Classical.PolarFourth
public import GITheory.LogSquared.Classical.Covectors

@[expose] public section

/-!
# Using the decoded orthogonal quotient without a second group search
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open _root_.CFSG.Open GI.Simple.ClassicalBridge
variable {E K X : Type} [Field E] [Field K] [Algebra E K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} {Q : ProjectiveRight E J X}

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    [DecidableEq E] [Finite F] [DecidableEq F] {n p : ℕ} [Fact p.Prime] [CharP F p]

theorem polar_output (main : GI.CFSG) (hp : (p : K) ≠ 0)
    (A : Matrix (Fin n) (Fin n) F) (hn : 20 ≤ n)
    (hr : (quadratic A).polarBilin.Nondegenerate)
    (e : Central (matrixOmega (value A)) ≃* T) (hJ : GI.Simple.inner T ≤ J)
    (hi : Absolute K Q (innerAction hJ)) (hd : 2 ≤ finrank E X)
    (w : CoverTable F) {v : List X} (hv : Spans E v)
    {forms : List (Dual E X)} (hf : Spans E forms)
    {s : List J} (hg : listGroup s = ⊤) : HasLines Q := by
  let _ := ZMod.algebra F p
  let _ := formEq hv
  let r := (w.rows.product w.rows).filter fun a => decide (a ≠ 0)
  have ha (a : F × F) (h : a ≠ 0) : a ∈ r := by
    rcases a with ⟨a,b⟩
    exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨w.all a,w.all b⟩,decide_eq_true h⟩
  have hb (a : F × F) (h : a ∈ r) : a ≠ 0 := of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero (α := F))
  obtain ⟨S⟩ := Polar.schedule hr
  let q := QuotientGroup.mk' (Subgroup.center (matrixOmega (value A)))
  let π := e.toMonoidHom.comp q
  have hk : π.ker = Subgroup.center (matrixOmega (value A)) := by
    ext g
    change e (q g) = 1 ↔ _
    rw [← map_one e,e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff g
  let f := π.comp (omegaCoords A).toMonoidHom
  have hs : Function.Surjective f :=
    e.surjective.comp ((QuotientGroup.mk'_surjective _).comp (omegaCoords A).surjective)
  have hm : 20 ≤ finrank F (Fin n → F) := by rwa [finrank_pi,Fintype.card_fin]
  exact ⟨_, Polar.polar_fourth f hJ Q l r S forms (v.map (Dual.eval E X)) s main
    (prime_ne (E := E) p hp) hr hm hs (pull_center π hk.le _ (omegaCoords A).injective)
    (inner_pull hi hs).inner hd hl ha hb hf
    (hv.image (Dual.eval E X) (bijective_dual_eval E X).2) hg⟩

end GI.LogSquared.Models

