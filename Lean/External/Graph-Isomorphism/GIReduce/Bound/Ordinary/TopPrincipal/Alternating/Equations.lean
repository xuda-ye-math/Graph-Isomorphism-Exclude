module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Triples
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Prescribed

@[expose] public section

/-!
# Linear equations for all invariant forms

For each pair of ordered triples, subtract the identity from the
commutator of the dual matrices. The common kernel consists exactly
of the invariant forms. The construction uses only the given field
and the chosen projective lifts.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating

open GI.FiniteAlgebra Module
open scoped commutatorElement

variable {X H F V : Type} [Fintype X] [DecidableEq X] [Group H]
    [Field F] [AddCommGroup V] [Module F V]
    (ρ : ProjectiveRight F H V) (σ : alternatingGroup X →* H)

def equation (p : Tests X) : End F (Dual F V) :=
  ((dualLift ρ).pair (σ (three p.1)) (σ (three p.2))).val - LinearMap.id

def equations : Dual F V →ₗ[F] (Tests X → Dual F V) :=
  LinearMap.pi (equation ρ σ)

theorem equations_zero (φ : Dual F V) : equations ρ σ φ = 0 ↔
    ∀ p : Tests X, ((dualLift ρ).pair (σ (three p.1)) (σ (three p.2))).val φ = φ := by
  rw [funext_iff]
  simp only [equations,LinearMap.pi_apply,equation,LinearMap.sub_apply,
    LinearMap.id_apply,Pi.zero_apply,sub_eq_zero]

theorem line_iff_equations (h : Nat.card X = 0 ∨ 5 ≤ Nat.card X) (φ : Dual F V) :
    Line ρ σ.range φ ↔ equations ρ σ φ = 0 := by
  let L := dualLift ρ
  let T := σ.range.comap L.q
  let U := (MulAction.stabilizer (End F (Dual F V))ˣ φ).comap L.f
  have he (x y : alternatingGroup X) :
      ⁅L.rep (σ x),L.rep (σ y)⁆ ∈ U ↔ (L.pair (σ x) (σ y)).val φ = φ := by
    change (L.f ⁅L.rep (σ x),L.rep (σ y)⁆).val φ = φ ↔ _
    rw [map_commutatorElement]
    rfl
  rw [equations_zero]
  constructor
  · intro hφ p
    apply (he _ _).mp
    have ht (x : alternatingGroup X) : L.rep (σ x) ∈ T := ⟨x,rfl⟩
    exact fixed_lifts ρ σ.range hφ (Subgroup.commutator_mem_commutator (ht _) (ht _))
  · intro hφ
    have ht : (U.map L.q).comap σ = ⊤ := by
      apply tests_generate h
      intro p
      refine ⟨⁅L.rep (σ (three p.1)),L.rep (σ (three p.2))⁆,(he _ _).mpr (hφ p),?_⟩
      rw [map_commutatorElement,map_commutatorElement,L.section_eq,L.section_eq]
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,hg,hx⟩ := (show σ x ∈ U.map L.q from
      show x ∈ (U.map L.q).comap σ by rw [ht]; exact Subgroup.mem_top _)
    obtain ⟨a,ha⟩ := lift_factor ρ g
    have hu : ((dualLift ρ).f g).val φ = φ := hg
    refine ⟨a,fun v => ?_⟩
    rw [← hx]
    exact (ha φ v).trans (by rw [hu])

end GI.Vector.Coordinates.Alternating
