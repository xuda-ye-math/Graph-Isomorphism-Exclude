module

public import GITheory.Group.Height.Outer.PSU.Basic
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# Centers of Sylow subgroups under automorphisms

A central subgroup identified as the center of a particular Sylow
subgroup is sent by every automorphism to an inner conjugate. We
apply this directly to the image of a Sylow subgroup, so the
kernel of the quotient need not be a p-group.
-/

namespace GI.Height.OuterBudget.Unitary.Recognize

open Subgroup

variable {G T : Type*} [Group G] [Group T] {p : ℕ}

def middle (S : Subgroup T) : Subgroup T := S ⊓ centralizer (S : Set T)

theorem mem_middle {S : Subgroup T} {x : T} :
    x ∈ middle S ↔ x ∈ S ∧ ∀ y ∈ S, y * x = x * y := Iff.rfl

theorem middle_map (S : Subgroup T) (a : MulAut T) :
    (middle S).map a.toMonoidHom = middle (S.map a.toMonoidHom) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine mem_middle.mpr ⟨⟨x,hx.1,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    rw [← map_mul,← map_mul,(mem_middle.mp hx).2 y hy]
  intro x hx
  obtain ⟨⟨y,hy,rfl⟩,hh⟩ := mem_middle.mp hx
  refine ⟨y,mem_middle.mpr ⟨hy,fun z hz => ?_⟩,rfl⟩
  apply (show Function.Injective a.toMonoidHom from a.injective)
  rw [map_mul,map_mul]
  exact hh _ ⟨z,hz,rfl⟩

theorem conjugate_middle [Finite G] [Fact p.Prime] (S : Sylow p G)
    (q : G →* T) (hq : Function.Surjective q) (a : MulAut T) :
    ∃ g : G, (middle (S.map q)).map a.toMonoidHom =
      (middle (S.map q)).map (MulAut.conj (q g)).toMonoidHom := by
  let _ : Finite T := Finite.of_surjective q hq
  let P := S.mapSurjective hq
  let Q := P.mapSurjective (show Function.Surjective a.toMonoidHom from a.surjective)
  obtain ⟨t,ht⟩ := MulAction.exists_smul_eq T P Q
  obtain ⟨g,rfl⟩ := hq t
  refine ⟨g,?_⟩
  rw [middle_map,middle_map]
  exact congrArg (fun H : Sylow p T => middle H.toSubgroup) ht.symm

end GI.Height.OuterBudget.Unitary.Recognize
