module

public import GITheory.LogSquared.Classical.PolarDrop
public import GITheory.LogSquared.Classical.PolarEmbedding

@[expose] public section

/-!
# Killing the tail of a functional by a single translation
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Module (ZMod p) W]
    [IsScalarTower (ZMod p) F W] [Finite F] [Finite W]
    (P : Plane Q) (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ finrank F W)
    (l : Dual (ZMod p) W)

include hq hd

theorem clear_tail (hl : l ≠ 0) :
    ∃ h : omegaGroup Q, ∀ v : P.rest, l (h.val v.val) = 0 := by
  obtain ⟨g,hg⟩ := detect P hq hd l hl
  let φ (c : P.rest) : Dual (ZMod p) P.rest :=
    l.comp (((g * slide P hq hd c).val.restrictScalars (ZMod p)).toLinearMap.comp
      (P.rest.subtype.restrictScalars (ZMod p)))
  have inj : Function.Injective φ := by
    intro a b he
    by_contra hn
    obtain ⟨w,hw⟩ := one_pair P hq (Ne.symm hn)
    have hv : l (g.val ((slide P hq hd b).val w.val)) =
        l (g.val ((slide P hq hd a).val w.val)) := LinearMap.congr_fun he.symm w
    have eq := sub_eq_zero.mpr hv
    rw [← map_sub,← map_sub,slide_rest,slide_rest,add_sub_add_left_eq_sub,
      ← sub_smul,neg_sub_neg,hw,one_smul] at eq
    exact hg eq
  let _ := Module.Finite.of_finite (R := ZMod p) (M := ↥P.rest)
  have size : Nat.card P.rest = Nat.card (Dual (ZMod p) P.rest) := by
    rw [natCard_eq_pow_finrank (K := ZMod p) (V := Dual (ZMod p) P.rest),
      Subspace.dual_finrank_eq,← natCard_eq_pow_finrank]
  let _ : Finite (Dual (ZMod p) P.rest) := Finite.of_injective
    (fun f : Dual (ZMod p) P.rest => (f : P.rest → ZMod p))
    (fun _ _ h => LinearMap.ext (congrFun h))
  obtain ⟨c,hc⟩ := ((Nat.bijective_iff_injective_and_card φ).mpr ⟨inj,size⟩).2 0
  exact ⟨g * slide P hq hd c,fun v => LinearMap.congr_fun hc v⟩

theorem normal_form (hl : l ≠ 0) :
    ∃ h : omegaGroup Q, ∀ (k : omegaGroup P.tail) (v : W),
      l (h.val ((extend P k).val v)) = l (h.val v) := by
  obtain ⟨h,hh⟩ := clear_tail P hq hd l hl
  refine ⟨h,fun k v => ?_⟩
  obtain ⟨x,rfl⟩ := P.surjective v
  change l (h.val ((extend P k).val (x.1.1 • P.u + x.1.2 • P.v + x.2.val))) =
    l (h.val (x.1.1 • P.u + x.1.2 • P.v + x.2.val))
  rw [extend_apply,map_add,map_add,hh,map_add h.val _ x.2.val,map_add l _ (h.val x.2.val),hh]

end GI.LogSquared.Classical.Polar
