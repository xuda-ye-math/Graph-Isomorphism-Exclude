module

public import GITheory.LogSquared.Classical.PolarRun
public import GITheory.LogSquared.Classical.PolarSingleton
public import GITheory.LogSquared.Classical.PolarDualFamily

@[expose] public section

/-!
# A representative list from the first surviving vector
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal GI.FiniteAlgebra Natural Module Twist.Data Submodule
attribute [local instance] finiteAut

variable {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Finite W] [Finite F]
    {Q : QuadraticForm F W} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {J : Subgroup (MulAut T)}
    (f : omegaGroup Q →* T) (hJ : GI.Simple.inner T ≤ J) (ρ : ProjectiveRight K J M)

variable [DecidableEq M] [DecidableEq F]
    (l : Dual (ZMod p) F) (r : List (F × F)) (S : Schedule F Q)
    (b : ℕ) (input : List M) (forms : List (Dual K M)) (gens : List J)

def finish {J : Type*} [Group J] (σ : ProjectiveRight K J M)
    (b : ℕ) (forms : List (Dual K M)) (gens : List J) (s : List M) : List M :=
  match s.find? (fun x => decide (x ≠ 0)) with
  | none => []
  | some x => output σ forms gens b [x]

noncomputable def build : List M :=
  finish ρ b forms gens (scan (S.rows l r (ρ.comap (toInner f hJ))) input)

set_option exponentiation.threshold 400

theorem build_spec (main : GI.CFSG) (hp : (p : K) ≠ 0) (hq : Q.polarBilin.Nondegenerate)
    (hm : 20 ≤ finrank F W) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center (omegaGroup Q))
    (hi : InnerIrreducible ρ (toInner f hJ)) (hd : 2 ≤ finrank K M)
    (hl : l 1 = 1) (hall : ∀ a, a ≠ 0 → a ∈ r) (hn : ∀ a ∈ r, a ≠ 0)
    (hb : (finrank K M)^(48+2*GI.CFSG.Scale.outerPower) ≤ b)
    (hx : Spans K input) (hu : Spans K forms) (hg : listGroup gens = ⊤) :
    FullList ρ b (build f hJ ρ l r S b input forms gens) := by
  have : Nontrivial M := finrank_pos_iff.mp (by omega : 0 < finrank K M)
  let σ := ρ.comap (toInner f hJ)
  let s := scan (S.rows l r σ) input
  have result : Result (Nat.card F) σ s := S.run l r σ hl hp hall hn hx
  change FullList ρ b (finish ρ b forms gens s)
  rw [finish]
  cases he : s.find? (fun x => decide (x ≠ 0)) with
  | none =>
    obtain ⟨x,hx,hn⟩ := result.exists_ne
    exact False.elim (List.find?_eq_none.mp he x hx (decide_eq_true hn))
  | some x =>
    have hn : x ≠ 0 := of_decide_eq_true (List.find?_some (p := fun y : M => decide (y ≠ 0)) he)
    refine singleton_full ρ _ hi hn ?_ hu hg
    let μ := toInner (MonoidHom.id T) hJ
    have hi' : InnerIrreducible ρ μ := fun U h => hi U fun g => h (f g)
    have hb' := initial_bound ρ μ hp hq (by omega) f hk hi' hd
    obtain ⟨hw,hr⟩ := absorb Nat.card_pos hm hb'
    let _ := Module.Finite.of_finite (R := F) (M := W)
    rw [← natCard_eq_pow_finrank (K := F) (V := W)] at hw
    apply (coset_cover ρ (toInner f hJ) (x := x) (result.bound x (List.mem_of_find?_eq_some he))).mono
    apply le_trans _ hb
    rw [pow_add,mul_comm ((finrank K M)^48)]
    exact Nat.mul_le_mul (outer_index f hJ main hf hw) hr

end GI.LogSquared.Classical.Polar
