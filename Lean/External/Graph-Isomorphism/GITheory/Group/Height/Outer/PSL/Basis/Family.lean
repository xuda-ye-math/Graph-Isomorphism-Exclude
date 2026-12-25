module

public import GITheory.Group.Height.Outer.PSL.Star.Ray

@[expose] public section

/-!
# Incidence of a single family of rays

If each pair of rays shares either a direction or a functional line,
the whole family shares one of these two lines. In particular each of
its functionals kills every direction in the family.
-/

namespace GI.Height.OuterBudget.Star

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

def SameDirections (X : ι → Ray F V) : Prop :=
  ∀ i j, Submodule.span F {(X i).v} = Submodule.span F {(X j).v}

def SameForms (X : ι → Ray F V) : Prop :=
  ∀ i j, Submodule.span F {(X i).f} = Submodule.span F {(X j).f}

theorem common_line {A B : Type*} (v : ι → A) (f : ι → B)
    (h : ∀ i j, v i = v j ∨ f i = f j) :
    (∀ i j, v i = v j) ∨ ∀ i j, f i = f j := by
  by_cases hv : ∀ i j, v i = v j
  · exact Or.inl hv
  simp only [not_forall] at hv
  obtain ⟨i,j,hij⟩ := hv
  have e := (h i j).resolve_left hij
  have eq (k : ι) : f i = f k := by
    rcases h i k with hk|hk
    · exact e.trans ((h j k).resolve_left fun he => hij (hk.trans he.symm))
    exact hk
  exact Or.inr fun a b => (eq a).symm.trans (eq b)

theorem family {X : ι → Ray F V}
    (h : ∀ i j, Submodule.span F {(X i).v} = Submodule.span F {(X j).v} ∨
      Submodule.span F {(X i).f} = Submodule.span F {(X j).f}) :
    SameDirections X ∨ SameForms X :=
  common_line (fun i => Submodule.span F {(X i).v}) (fun i => Submodule.span F {(X i).f}) h

theorem zero_on_direction {v w : V} {f : Module.Dual F V}
    (h : Submodule.span F {v} = Submodule.span F {w}) (hz : f w = 0) :
    f v = 0 := by
  have hm : v ∈ Submodule.span F {w} := h ▸ Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  rw [← ha,map_smul,hz,smul_zero]

theorem zero_on_form {v : V} {f g : Module.Dual F V}
    (h : Submodule.span F {f} = Submodule.span F {g}) (hz : g v = 0) :
    f v = 0 := by
  have hm : f ∈ Submodule.span F {g} := h ▸ Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  rw [← ha,LinearMap.smul_apply,hz,smul_zero]

theorem family_zero {X : ι → Ray F V} (h : SameDirections X ∨ SameForms X) (i j : ι) :
    (X i).f (X j).v = 0 := by
  rcases h with h|h
  · exact zero_on_direction (h j i) (X i).kill
  exact zero_on_form (h i j) (X j).kill

end GI.Height.OuterBudget.Star
