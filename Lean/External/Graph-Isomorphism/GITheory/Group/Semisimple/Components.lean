module

public import GITheory.Group.Semisimple.Minimal

@[expose] public section

/-!
# The commuting simple components in a radical-free group

Use the coordinate subgroups of the direct-power presentations of all
minimal normal subgroups. Distinct coordinates commute, and distinct
minimal normal subgroups centralize each other.
-/

namespace GI.RadicalFree

variable {Q : Type*} [Group Q] (P : ∀ M : minima Q, Power M)

abbrev Index := Σ M, (P M).index

abbrev simpleType (i : Index P) := (P i.1).T

noncomputable def component (i : Index P) : simpleType P i →* Q :=
  let M := P i.1
  let j := ((Simple.factor M.T i.2).subtype).comp
    (Simple.factorEquiv M.T i.2).symm.toMonoidHom
  i.1.val.subtype.comp (M.equivalence.symm.toMonoidHom.comp j)

theorem component_injective (i : Index P) : Function.Injective (component P i) :=
  i.1.val.subtype_injective.comp ((P i.1).equivalence.symm.injective.comp
    ((Simple.factor _ i.2).subtype_injective.comp (Simple.factorEquiv _ i.2).symm.injective))

theorem component_mem (i : Index P) (g : simpleType P i) :
    component P i g ∈ i.1.val := Subtype.property _

theorem components_commute (i j : Index P) (hne : i ≠ j)
    (g : simpleType P i) (k : simpleType P j) :
    component P i g * component P j k = component P j k * component P i g := by
  rcases i with ⟨M,i⟩
  rcases j with ⟨N,j⟩
  by_cases he : M = N
  · subst N
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    let u := (Simple.factorEquiv (P M).T i).symm g
    let v := (Simple.factorEquiv (P M).T j).symm k
    have hc : u.val * v.val = v.val * u.val :=
      Subgroup.mem_centralizer_iff.mp ((Simple.factor_centralizer i v.val).mpr
        (Simple.mem_factor.mp v.property _ hij)) _ u.property
    let f := M.val.subtype.comp (P M).equivalence.symm.toMonoidHom
    exact (map_mul f _ _).symm.trans ((congrArg f hc).trans (map_mul f _ _))
  · have hmn := (minimal N).distinct_centralize (minimal M) (fun h => he (Subtype.ext h.symm))
    exact Subgroup.mem_centralizer_iff.mp (hmn (component_mem P ⟨N,j⟩ k)) _
      (component_mem P ⟨M,i⟩ g)

end GI.RadicalFree
