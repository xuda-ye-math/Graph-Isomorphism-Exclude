module

public import GITheory.Group.Services.Search.Domain
public import GITheory.Table.Fixed.Alternating.Recognize

@[expose] public section

/-!
# Searching a presented alternating quotient

The search domain is a faithful permutation group with generator
lists for itself and the kernel of a surjection. The order is known
and the degree of the natural model is bounded. Only an element of
the permutation group, with its three-cycle property, is needed.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Service GI.Tables.Label.Decode

structure Presentation (s d : ℕ) (A T : Type) [Group A] [Group T] where
  domain : Domain A (Fin s)
  project : A →* T
  onto : Function.Surjective project
  gens : List A
  generated : listGroup gens = ⊤
  short : gens.length ≤ s ^ 2
  low : List A
  kernel : listGroup low = project.ker
  short_low : low.length ≤ s ^ 2
  order : ℕ
  exact_order : order = Nat.card T
  model : ∃ v, 9 ≤ v ∧ v ≤ d ∧ Nonempty (T ≃* Alt v)

namespace Presentation

variable {A T : Type} [Group A] [Group T] {d s : ℕ} (y : Presentation s d A T)

abbrev eqA : DecidableEq A := y.domain.faithful.decidableEq

structure Hit where
  g : A
  triple : ∃ v, 9 ≤ v ∧ v ≤ d ∧ ∃ f : T ≃* Alt v, (f (y.project g)).val.IsThreeCycle

theorem exists_hit : Nonempty y.Hit := by
  obtain ⟨v,hv,hd,⟨f⟩⟩ := y.model
  let x : Fin v := ⟨0,by omega⟩
  obtain ⟨p,hp,_,_⟩ := fresh (X := Fin v) (x := x)
    (by rw [Fintype.card_fin]; exact hv) ∅ (by simp) (by simp)
  obtain ⟨t,ht⟩ := Sample.realises f hp
  obtain ⟨a,rfl⟩ := y.onto t
  exact ⟨a,v,hv,hd,f,show (Sample.image f (y.project a)).IsThreeCycle from ht.symm ▸ hp⟩

def sample (h : y.Hit) : Sample T d where
  generators := y.gens.map y.project
  generated := by rw [listGroup_map,y.generated,Subgroup.map_top_of_surjective _ y.onto]
  marker := y.project h.g
  witness := h.triple

theorem sample_length (h : y.Hit) : (y.sample h).generators.length ≤ s ^ 2 :=
  (List.length_map _).le.trans y.short

end Presentation

structure Finder (d : ℕ) where
  find {A T : Type} [Group A] [Group T] {s : ℕ} (y : Presentation s d A T) : y.Hit × ℕ

end GI.Tables.Fixed.Recognition
