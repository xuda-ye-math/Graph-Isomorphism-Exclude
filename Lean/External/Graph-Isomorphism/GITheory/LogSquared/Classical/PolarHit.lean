module

public import GITheory.LogSquared.Classical.PolarTests
public import GITheory.LogSquared.Classical.PolarBranch

@[expose] public section

/-!
# A successful scan produces the next spanning list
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

variable [Finite F] [FiniteDimensional K M] [DecidableEq M]
    (hl : l 1 = 1) (hp : (p : K) ≠ 0) (hq : Q.polarBilin.Nondegenerate)
    (hd : 7 ≤ finrank F W) (hn : ∀ a ∈ r, a ≠ 0)
    {s : List M} (hs : Spans K s)

include hl hp hq hd hn hs in
theorem tests_some {A : Module.End K M} (ha : (tests ρ B P C l r).find? (hit s) = some A) :
    ∃ S : Submodule K M, Nontrivial S ∧
      Nat.card F ^ (finrank F W - 2) * finrank K S ≤ finrank K M ∧
      Invariant ρ (B.H.comp (extend P)) S ∧
      ∃ t : List S, Spans K t ∧ s.map A = t.map S.subtype := by
  obtain ⟨a,ha',rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some ha)
  let τ := operators ρ B P C
  let f := probe P l a
  have he := probe_axis P l hl (hn a ha')
  have hne : f ≠ 0 := fun h => zero_ne_one (α := ZMod p)
    (by change f _ = _ at he; rw [h] at he; exact he)
  let g := restrictProject τ f (axis P a) he
  obtain ⟨x,_,hx⟩ := (hit_iff _ _).mp (List.find?_some ha)
  have nt : Nontrivial (cell τ f) := ⟨g x,0,fun h => hx (congrArg Subtype.val h)⟩
  refine ⟨cell τ f,nt,polar_bound hq hd f τ hp hne (fun h => ⟨_,operators_conj ρ B P C h⟩),
    ?_,s.map g,hs.image g (project_onto _ _ _ he hp),?_⟩
  · intro k
    have eqv := operators_conj ρ B P C (extend P k⁻¹)
    rw [map_inv,map_inv,inv_inv] at eqv
    exact preserves_cell f τ _ _ eqv (probe_fixed P l a k⁻¹)
  rw [List.map_map]
  rfl

end GI.LogSquared.Classical.Polar
