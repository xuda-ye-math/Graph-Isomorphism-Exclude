module

public import GITheory.Group.Services.Search.Exposure
public import GITheory.Group.Maps.Compute

@[expose] public section

/-!
# Computing the simple quotient map in exposed coordinates

For a simple target an exposure supplies a permutation copy and
lifts of its generators. Pair these lifts with the denominator
generators, then recover the permutation of any source element by
sifting. The abstract isomorphism is used only in the proof.
-/

namespace GI.Service.Exposure

open Function

variable {G T X : Type} [Group G] [Group T] {q : G →* T} {n : ℕ}
    (E : Exposure q n) (l : List G)

def pairs := E.gens.map (fun g => (g,E.lift g)) ++ productGenerators ([] : List E.A) l

theorem pairs_length (hl : l.length ≤ n ^ 2) : (E.pairs l).length ≤ 2 * n ^ 2 := by
  simp only [pairs,productGenerators,List.length_append,List.length_map,List.length_nil]
  have := E.length
  omega

theorem generated_pairs (hl : listGroup l = q.ker) (e : E.A ≃* T)
    (he : ∀ a, q (E.lift a) = e a) :
    listGroup (E.pairs l) = equalPairs e.toMonoidHom q := by
  rw [pairs,listGroup_append,listGroup_product,hl,show listGroup ([] : List E.A) = ⊥ by
    simp [listGroup]]
  apply equalPairs_generated _ _ _ _ bot_le
  · intro p hp
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
    exact (he g).symm
  simpa [List.map_map,Function.comp_def] using E.generated

variable [Fintype X] [DecidableEq X] (D : Domain G X)

def recover : G → E.A :=
  Paired.lift E.domain.ρ D.ρ E.points D.points (E.pairs l)

theorem recover_eq (hl : listGroup l = q.ker)
    (e : E.A ≃* T) (he : ∀ a, q (E.lift a) = e a) (g : G) :
    e (E.recover l D g) = q g :=
  Paired.lift_correct _ _ _ _ E.covers D.covers E.domain.faithful D.faithful _
    (E.generated_pairs l hl e he) _ (e.surjective _)

variable [IsSimpleGroup T] (hl : listGroup l = q.ker)

def forward : G →* E.A where
  toFun := E.recover l D
  map_one' := by
    obtain ⟨e,he⟩ := E.simple
    apply e.injective
    rw [E.recover_eq l D hl e he,map_one,map_one]
  map_mul' a b := by
    obtain ⟨e,he⟩ := E.simple
    apply e.injective
    rw [map_mul,E.recover_eq l D hl e he,E.recover_eq l D hl e he,E.recover_eq l D hl e he,map_mul]

theorem forward_eq (e : E.A ≃* T) (he : ∀ a, q (E.lift a) = e a) (g : G) :
    e (E.forward l D hl g) = q g := E.recover_eq l D hl e he g

theorem forward_left (a : E.A) : E.forward l D hl (E.lift a) = a := by
  obtain ⟨e,he⟩ := E.simple
  exact e.injective ((E.forward_eq l D hl e he _).trans (he _))

theorem forward_onto : Surjective (E.forward l D hl) :=
  fun a => ⟨E.lift a,E.forward_left l D hl a⟩

theorem forward_ker : (E.forward l D hl).ker = q.ker := by
  obtain ⟨e,he⟩ := E.simple
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← e.injective.eq_iff,E.forward_eq l D hl e he,map_one]

end GI.Service.Exposure
