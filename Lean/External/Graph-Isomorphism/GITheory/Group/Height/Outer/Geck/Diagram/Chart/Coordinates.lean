module

public import GITheory.Group.Height.Outer.Geck.Diagram.Chart.Order

@[expose] public section

/-!
# Equivariant parameters for a root order

Conjugating a product by a torus element scales every root factor.
Uniqueness of the factors therefore supplies the character action on
the full coordinate system, with no compatibility needed between fields.
-/

noncomputable section

namespace GI.Geck.Bruhat

open scoped Classical

variable {G I : Type*} [Group G] {X : I → Subgroup G} {P : I → Prop} {U : Subgroup G}

namespace RootOrder

variable {H : Subgroup G} {F : I → Type*} [∀ i, Field (F i)]
  (C : RootOrder X P U) (w : RootWeights H X F)

def parameter (u : U) (i : I) : F i := ((w.mem i _).mp (C.factor_mem u i)).choose

theorem parameter_spec (u : U) (i : I) : w.x i (C.parameter w u i) = C.factor u i :=
  ((w.mem i _).mp (C.factor_mem u i)).choose_spec

theorem parameter_zero (u : U) (i : I) : C.parameter w u i = 0 ↔ C.factor u i = 1 := by
  rw [← (w.inj i).eq_iff,C.parameter_spec,w.x_zero]

theorem parameter_scale (h : H) (u v : U) (he : h.val * u.val * h.val⁻¹ = v.val)
    (i : I) (hi : P i) : C.parameter w v i = (w.χ i h).val * C.parameter w u i := by
  let a := MulAut.conj h.val
  have hm (j : I) : a (C.factor u j) ∈ X j := by
    change h.val * C.factor u j * h.val⁻¹ ∈ X j
    rw [← C.parameter_spec w,w.scale]
    exact w.x_mem _ _
  have hp : (C.roots.map (C.factor v)).prod = (C.roots.map (a ∘ C.factor u)).prod := by
    rw [C.factor_prod,← List.map_map,← map_list_prod,C.factor_prod]
    exact he.symm
  apply w.inj i
  rw [C.parameter_spec,← w.scale,C.parameter_spec]
  exact C.unique (C.factor_mem v) hm hp i hi

def coordinates :
    (w.reindex (fun i : {i // P i} => i.val)).Coordinates U where
  get u i := C.parameter w u i
  zero u h := C.factors_one u fun i hi => (C.parameter_zero w u i).mp (h ⟨i,hi⟩)
  le i := C.le i i.property
  line := by
    intro i u
    rw [C.factor_line u i i.property]
    constructor
    · exact fun h j hj => (C.parameter_zero w u j).mpr
        (h j j.property (fun he => hj (Subtype.ext he)))
    intro h j hj hne
    exact (C.parameter_zero w u j).mp
      (h ⟨j,hj⟩ (fun he => hne (congrArg Subtype.val he)))
  scale h u v he i := C.parameter_scale w h u v he i i.property

end RootOrder
end GI.Geck.Bruhat
end
