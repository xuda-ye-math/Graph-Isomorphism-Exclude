module

public import GITheory.Group.Height.Outer.Geck.Diagram.Chart.Order

@[expose] public section

/-!
# Transporting a root order along an automorphism
-/

noncomputable section

namespace GI.Geck.Bruhat

open scoped Classical

variable {G I : Type*} [Group G] {X : I → Subgroup G} {P : I → Prop} {U : Subgroup G}

namespace RootOrder

variable {Q : I → Prop} {V : Subgroup G}

def transfer (C : RootOrder X P U) (a : MulAut G) (s : Equiv.Perm I)
    (hp : ∀ i, Q (s i) ↔ P i) (hx : ∀ i, (X i).map a.toMonoidHom = X (s i))
    (hu : U.map a.toMonoidHom = V) : RootOrder X Q V where
  roots := C.roots.map s
  nodup := C.nodup.map s.injective
  mem i := by
    obtain ⟨j,rfl⟩ := s.surjective i
    rw [List.mem_map_of_injective s.injective,C.mem,hp]
  le i hi := by
    obtain ⟨j,rfl⟩ := s.surjective i
    rw [← hx,← hu]
    exact Subgroup.map_mono (C.le j ((hp j).mp hi))
  exists_factor := by
    rw [← hu]
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨f,hf,rfl⟩ := C.exists_factor g hg
    refine ⟨fun j => a (f (s.symm j)),?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := s.surjective i
      dsimp only
      rw [← hx,s.symm_apply_apply]
      exact ⟨_,hf j,rfl⟩
    rw [map_list_prod,List.map_map,List.map_map]
    simp [Function.comp_def]
  unique := by
    intro f f' hf hf' he i hi
    have hmem : ∀ g : I → G, (∀ j, g j ∈ X j) → ∀ j, a.symm (g (s j)) ∈ X j := by
      intro g hg j
      obtain ⟨x,hx',he'⟩ := (hx j).ge (hg (s j))
      change a x = g (s j) at he'
      rwa [← he',a.symm_apply_apply]
    have he' := congrArg a.symm he
    simp only [map_list_prod,List.map_map] at he'
    obtain ⟨j,rfl⟩ := s.surjective i
    exact a.symm.injective
      (C.unique (hmem f hf) (hmem f' hf') he' j ((hp j).mp hi))

end RootOrder
end GI.Geck.Bruhat
end
