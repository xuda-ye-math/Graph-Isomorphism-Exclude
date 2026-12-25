module

public import GIReduce.Abelian.Types.Synchronize
public import GITheory.Abelian.Types.PullCriterion
public import GIReduce.Bound.Intersection.Numbered

@[expose] public section

/-!
# The two projected cosets for the preliminary intersection

The right side contains all synchronized lifts of solutions. The left
side imposes the simultaneous action. Both are produced by forwarding
generator lists through homomorphisms.
-/

namespace GI.Abelian.Types.Projection.Recovery

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    {p : Projection H Q} (L : p.Recovery) (ρ : LinearRight F G V)

variable (M : Index ρ H → Index ρ H → Option (GeneratorCoset G))
    (x y : V)

variable [Finite V] [Fintype (Index ρ H)] [DecidableEq (Index ρ H)]
    (rows : List (Index ρ H)) (t : Option (GeneratorCoset Q))

variable {B : Type*} [Group B] (φ : p.synchronized ρ →* B)

def allowed : Option (GeneratorCoset B) :=
  (L.synchronize ρ M rows t).map (GeneratorCoset.project φ)

theorem allowed_bound (m n : ℕ)
    (h : ∀ a b u, M a b = some u → u.generators.length ≤ m)
    (ht : ∀ c, t = some c → c.generators.length ≤ n)
    (u : GeneratorCoset B) (hu : L.allowed ρ M rows t φ = some u) :
    u.generators.length ≤ n + rows.length * (m + L.extra) := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [GeneratorCoset.project,List.length_map]
  exact L.synchronize_length ρ M rows t m n h ht c hc

variable (h : Exact ρ M x y) (hr : ∀ a, a ∈ rows)
    (ht : (GeneratorCoset.interpret t).solutions = p.top ρ '' p.seek ρ x y)

include h hr ht in
theorem allowed_eq :
    (GeneratorCoset.interpret (L.allowed ρ M rows t φ)).solutions = p.second ρ φ x y := by
  rw [allowed,GI.Faithful.projected_solutions,L.synchronize_eq ρ M x y rows t h hr ht]
  rfl

include h hr ht in
theorem exact (hφ : φ.ker ≤ (p.denote ρ).ker) :
    p.first ρ φ ⁻¹' (GeneratorCoset.interpret (L.allowed ρ M rows t φ)).solutions =
      {g | ρ.act g x = y} :=
  (congrArg (fun S => p.first ρ φ ⁻¹' S) (L.allowed_eq ρ M x y rows t φ h hr ht)).trans
    (p.through ρ φ x y hφ)

end GI.Abelian.Types.Projection.Recovery
