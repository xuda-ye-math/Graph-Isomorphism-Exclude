module

public import GITheory.LogSquared.Classical.PureSquare

@[expose] public section

/-!
# Change of realization for projective representative lists
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module Submodule TensorProduct

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable {J : Type*} [Group J] {Q : ProjectiveRight E J V} {s : List V} {b : ℕ}

theorem listed_full {x : V} (h : Listed Q x b s) : FullList Q b s := by
  obtain ⟨hs,hn,hd,hsp,ho⟩ := h
  refine ⟨hs,hn,hd,hsp,?_⟩
  intro L hL j
  obtain ⟨i,rfl⟩ := (ho L).mp hL
  exact (ho _).mpr ⟨i*j,Q.subspaces.act_mul _ _ _⟩

variable {W : Type*} [AddCommGroup W] [Module E W] {R : ProjectiveRight E J W}
    (i : V ≃ₗ[E] W)

theorem project_image (s : List V) :
    project E (s.map i) = (project E s).map (Submodule.map i.toLinearMap) := by
  simp only [project,List.map_map,Function.comp_def,map_span,Set.image_singleton,
    LinearEquiv.coe_coe]

theorem FullList.transport (h : FullList Q b s)
    (hi : ∀ j x, i (Q.act j x) = R.act j (i x)) :
    FullList R b (s.map i) := by
  refine ⟨(List.length_map (f := i)).le.trans h.size,?_,?_,
    h.spans.image i.toLinearMap i.surjective,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact fun hz => h.nonzero x hx (i.injective (hz.trans (map_zero i).symm))
  · rw [project_image]
    exact h.distinct.map (Submodule.map_injective_of_injective i.injective)
  intro L hL j
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hL
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨z,hz,he⟩ := h.acted hx j
  rw [line_move,← hi]
  refine List.mem_map.mpr ⟨i z,List.mem_map_of_mem hz,?_⟩
  have eq := congrArg (Submodule.map i.toLinearMap) he
  rw [map_span,map_span,Set.image_singleton,Set.image_singleton] at eq
  exact eq

end GI.LogSquared.Classical.Twist.Data

