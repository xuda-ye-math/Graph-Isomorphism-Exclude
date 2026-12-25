module

public import GITheory.LogSquared.Classical.PolarMap
public import GITheory.LogSquared.Classical.PolarDetect
public import GITheory.LogSquared.Classical.PolarKernel

@[expose] public section

/-!
# The projector list and its empty result
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open GI.FiniteAlgebra Natural Module
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (ρ : ProjectiveRight K G M) (B : Heads Q G) (P : Plane Q) (C : Chart P)

variable [Fintype W] [DecidableEq F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    [Module (ZMod p) W] [IsScalarTower (ZMod p) F W] (l : Dual (ZMod p) F)
    (r : List (F × F))

noncomputable def test (a : F × F) : Module.End K M :=
  project (operators ρ B P C) (probe P l a) (axis P a)

noncomputable def tests : List (Module.End K M) := r.map (test ρ B P C l)

theorem tests_map {V : Type*} [AddCommGroup V] [Module K V] (σ : ProjectiveRight K G V)
    (i : V →ₗ[K] M) (hi : ∀ g x, ρ.act g (i x) = i (σ.act g x)) :
    List.Forall₂ (fun a b => ∀ x, a (i x) = i (b x))
      (tests ρ B P C l r) (tests σ B P C l r) := by
  induction r with
  | nil => exact .nil
  | cons a t ih => exact .cons (project_map ρ B P C σ i hi _ _) ih

variable [Finite F] [FiniteDimensional K M] [DecidableEq M]
    (hl : l 1 = 1) (hp : (p : K) ≠ 0) (hq : Q.polarBilin.Nondegenerate)
    (hd : 7 ≤ finrank F W)
    (hall : ∀ a, a ≠ 0 → a ∈ r) {s : List M} (hs : Spans K s)

include hl hp hq hd hall hs in
theorem tests_none (hn : (tests ρ B P C l r).find? (hit s) = none) (u : W) :
    B.Y u ∈ scalars ρ (MonoidHom.id G) := by
  let τ := operators ρ B P C
  by_contra hm
  have hx : ∃ x, act τ u x ≠ x := by
    by_contra! h
    have hz := operators_over ρ B P C u
    rw [show operators ρ B P C (ofAdd u) = 1 from LinearEquiv.ext h] at hz
    exact hm hz
  obtain ⟨x,hx⟩ := hx
  obtain ⟨a,ha,hc⟩ := probe_detects P l hl hq hd τ hp hx
    (fun h => ⟨_,operators_conj ρ B P C h⟩)
  let f := probe P l a
  have he := probe_axis P l hl ha
  let g := restrictProject τ f (axis P a) he
  have ht : Spans K (s.map g) := hs.image g (project_onto _ _ _ he hp)
  have : Nontrivial (cell τ f) := Submodule.nontrivial_iff_ne_bot.mpr hc
  obtain ⟨y,hy,hy'⟩ := ht.nonzero
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact List.find?_eq_none.mp hn _ (List.mem_map_of_mem (hall a ha))
    ((hit_iff s (test ρ B P C l a)).mpr ⟨z,hz,fun he => hy' (Subtype.ext he)⟩)

end GI.LogSquared.Classical.Polar
