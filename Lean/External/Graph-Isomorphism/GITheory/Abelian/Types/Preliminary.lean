module

public import GITheory.Abelian.Types.Class
public import GITheory.Abelian.Types.PullCriterion
public import GITheory.Abelian.Preliminary.Input

@[expose] public section

/-!
# Principal inputs to the direct preliminary task

The denoted first source projects onto every kernel image. Membership
of a kernel element in the second source is a conjunction of independent
point stabilizer conditions. These statements precede restriction to the
successful top coset.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

open GI.Abelian.Preliminary

variable [Finite V]

theorem covers : Covers (p.top ρ) (p.kernelProduct ρ) (p.original ρ).range := by
  intro a u
  obtain ⟨g,hg⟩ := p.diagonal_onto ρ a u
  exact ⟨p.diagonal ρ g,⟨g.val,rfl⟩,hg⟩

theorem independent (x : V) :
    Independent (p.top ρ) (p.kernelProduct ρ) (p.source ρ x) := by
  intro z h
  apply (p.fixed_iff ρ z x).mpr
  intro a
  obtain ⟨w,hw,he⟩ := h a
  have hf := (p.fixed_iff ρ w x).mp hw a
  change p.coordinates ρ w a = p.coordinates ρ z a at he
  rwa [he] at hf

omit [Finite V] in
theorem source_coset {x y : V} {z : p.enlarged ρ} (hz : z ∈ p.seek ρ x y) :
    RightSet (p.source ρ x) z = p.seek ρ x y :=
  ((p.linear ρ).vectors.transporter_eq x y hz).symm

variable [Fintype (Index ρ H)]

theorem first_source :
    ((p.denote ρ).comp (p.together ρ)).range = (p.original ρ).range :=
  congrArg MonoidHom.range (MonoidHom.ext (p.denote_together ρ))

theorem first_covers :
    Covers (p.top ρ) (p.kernelProduct ρ) ((p.denote ρ).comp (p.together ρ)).range := by
  rw [p.first_source]
  exact p.covers ρ

theorem full_second {x y : V} {z : p.enlarged ρ} (hz : z ∈ p.seek ρ x y) :
    p.denote ρ ⁻¹' RightSet (p.source ρ x) z = {w | (p.vectors ρ).act x w = y} := by
  rw [p.source_coset ρ hz]
  rfl

theorem presented_second {B : Type*} [Group B] (φ : p.synchronized ρ →* B)
    {x y : V} {z : p.enlarged ρ} (hz : z ∈ p.seek ρ x y) :
    p.second ρ φ x y = φ '' (p.denote ρ ⁻¹' RightSet (p.source ρ x) z) := by
  rw [p.full_second ρ hz]
  rfl

end GI.Abelian.Types.Projection
