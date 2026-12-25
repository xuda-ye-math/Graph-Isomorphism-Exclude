module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Rows
public import GITheory.Auxiliary.SingleExponential.Components.Common.Pass

@[expose] public section

/-!
# Entry invariants for component synchronization

When `Common.Successful` fails on a transitive `Demand`, the center map
cannot be injective: some center carries at least two distinct leaves.
Consequently `2 ≤ A.n`, the group acts nontrivially (`2 ≤ Fintype.card X`
for any faithful permutation action), and properness of each leaf
subalgebra forces `2 ≤ A.size`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Common
open Ideals Aggregate Module

section InjectiveCenter

variable {F G W Z : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {B : Family F G W} {σ : RightAction G Z} {c : Z → B.Center}
    (D : Leaves B.motion σ c)

/-- If the center map `c` is injective, independent local witnesses at each center
assemble into a simultaneous `Common.Source` unit for every `g : G`. -/
theorem injective_exists_source (hc : Function.Injective c) (g : G) :
    ∃ p : Wˣ, Common.Source D g p := by
  classical
  let u : ∀ i : B.Center, (Corner i)ˣ := fun i =>
    if h : ∃ z, c z = i then eqUnit (F := F) h.choose_spec (D.U h.choose g) else 1
  obtain ⟨p, hp, hcorr⟩ := B.corrections_surjective g u
  refine ⟨p, hp, fun z => ?_⟩
  rw [hcorr (c z)]
  have hex : ∃ z', c z' = c z := ⟨z, rfl⟩
  simp only [u, dite_eq_left hex]
  have hz : hex.choose = z := hc hex.choose_spec
  have hcast : ∀ {z₁ z₂ : Z} (ez : z₁ = z₂) (e : c z₁ = c z₂),
      eqUnit (F := F) e (D.U z₁ g) = D.U z₂ g := by
    rintro _ _ rfl _
    rfl
  rw [hcast hz hex.choose_spec]
  exact D.base z g

/-- If the center map `c` is injective, independent local target witnesses at each
center assemble into a simultaneous `Common.Target` unit at `1 : G`. -/
theorem injective_exists_target (hc : Function.Injective c) :
    ∃ p : Wˣ, Common.Target D 1 p := by
  classical
  let u : ∀ i : B.Center, (Corner i)ˣ := fun i =>
    if h : ∃ z, c z = i then eqUnit (F := F) h.choose_spec (D.V h.choose) else 1
  obtain ⟨p, hp, hcorr⟩ := B.corrections_surjective 1 u
  refine ⟨p, hp, fun z => ?_⟩
  rw [hcorr (c z)]
  have hex : ∃ z', c z' = c z := ⟨z, rfl⟩
  simp only [u, dite_eq_left hex]
  have hz : hex.choose = z := hc hex.choose_spec
  have hcast : ∀ {z₁ z₂ : Z} (ez : z₁ = z₂) (e : c z₁ = c z₂),
      eqUnit (F := F) e (D.V z₁) = D.V z₂ := by
    rintro _ _ rfl _
    rfl
  rw [hcast hz hex.choose_spec]
  exact D.target z

/-- Failure of simultaneous generator/target success rules out injectivity of `c`. -/
theorem not_injective_of_not_successful {l : List G}
    (hf : ¬ ((∃ p, Common.Target D 1 p) ∧ ∀ g ∈ l, ∃ p, Common.Source D g p)) :
    ¬ Function.Injective c := fun hc =>
  hf ⟨injective_exists_target D hc, fun g _ => injective_exists_source D hc g⟩

end InjectiveCenter

section DemandInvariants

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} (A : Demand P R x y d)

/-- Any finite-dimensional `F`-algebra with a proper `F`-subalgebra has dimension at least 2. -/
theorem two_le_finrank_of_proper {A₀ : Type*} [Ring A₀] [Algebra F A₀] [FiniteDimensional F A₀]
    (K : Subalgebra F A₀) (hK : K ≠ ⊤) : 2 ≤ finrank F A₀ := by
  by_contra hlt
  have hle : finrank F A₀ ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  apply hK
  apply top_unique
  intro a _
  have h1 : (1 : A₀) ≠ 0 := by
    intro hzero
    have hsub : Subsingleton A₀ := subsingleton_of_zero_eq_one hzero.symm
    exact hK (top_unique fun b _ => by
      rw [Subsingleton.elim b 0]; exact K.zero_mem)
  have hspan_le : (Submodule.span F {(1 : A₀)}) ≤ K.toSubmodule := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact K.one_mem
  have hfin1 : 1 ≤ finrank F (Submodule.span F {(1 : A₀)}) := by
    rw [finrank_span_singleton h1]
  have hfinK : finrank F A₀ ≤ finrank F K.toSubmodule :=
    hle.trans (hfin1.trans (Submodule.finrank_mono hspan_le))
  have htop : K.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hfinK)
  exact htop.ge Submodule.mem_top

/-- Every `Demand` has corner dimension `2 ≤ A.size`. -/
theorem demand_two_le_size : 2 ≤ A.size :=
  two_le_finrank_of_proper (A.rules.K A.first) (A.rules.proper A.first)

/-- Non-injectivity of `A.c` gives `2 ≤ A.n`. -/
theorem demand_two_le_n (hni : ¬ Function.Injective A.c) : 2 ≤ A.n := by
  by_contra hlt
  have hle : A.n ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  apply hni
  intro i j _
  exact Fin.ext (by omega)

/-- Non-injectivity of `A.c` on a transitive `Demand` implies `G` is nontrivial. -/
theorem demand_nontrivial_group (hni : ¬ Function.Injective A.c) : ∃ g : G, g ≠ 1 := by
  have hex : ∃ i j : A.Index, i ≠ j := by
    by_contra hall
    apply hni
    intro i j _
    by_contra hne
    exact hall ⟨i, j, hne⟩
  obtain ⟨i, j, hij⟩ := hex
  obtain ⟨g, hg⟩ := A.trans i j
  refine ⟨g, fun h1 => hij ?_⟩
  rw [h1, A.action.act_one] at hg
  exact hg

/-- Any faithful permutation action of a nontrivial group on `X` has `2 ≤ Fintype.card X`. -/
theorem demand_two_le_degree {X : Type*} [Fintype X]
    (π : G →* Equiv.Perm X) (hi : Function.Injective π)
    (hni : ¬ Function.Injective A.c) : 2 ≤ Fintype.card X := by
  obtain ⟨g, hg⟩ := demand_nontrivial_group A hni
  by_contra hlt
  have hle : Fintype.card X ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  have hsubX : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hle
  have hsubP : Subsingleton (Equiv.Perm X) := inferInstance
  exact hg (hi (Subsingleton.elim (π g) (π 1)))

end DemandInvariants

end GI.Auxiliary.SingleExponential.Components.Synchronization
