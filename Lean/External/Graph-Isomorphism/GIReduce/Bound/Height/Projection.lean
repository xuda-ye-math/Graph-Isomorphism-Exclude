module

public import GIReduce.Bound.Height.Scan
public import GIReduce.Bound.Height.Forward
public import GIReduce.Bound.Height.Extend

@[expose] public section

/-!
# Explicit maps to simple permutation quotients

Each simple section in the scan is replaced by its faithful exposed
copy. Test whether the projection extends from the upper endpoint to
the full group, retaining the extended projection exactly on success.
-/

namespace GI.Height.Compute

open Service Function

structure Projection (G : Type) [Group G] (n : ℕ) where
  T : Type
  [group : Group T]
  simple : IsSimpleGroup T
  perfect : Group.IsPerfect T
  X : Type
  [fintype : Fintype X]
  [eq : DecidableEq X]
  degree : Fintype.card X ≤ n
  domain : Domain T X
  p : G →* T
  onto : Surjective p

attribute [instance] Projection.group Projection.simple Projection.perfect Projection.fintype
  Projection.eq

variable {G H : Type} [Group G] [Group H] {n : ℕ}

namespace Projection

variable (y : Projection G n)

instance eqT : DecidableEq y.T := y.domain.faithful.decidableEq
instance finite : Finite y.T := Finite.of_injective _ y.domain.faithful

def Equivalent (q : G →* H) := ∃ e : y.T ≃* H, ∀ g, e (y.p g) = q g

theorem Equivalent.ker {q : G →* H} (h : y.Equivalent q) : y.p.ker = q.ker := by
  obtain ⟨e,he⟩ := h
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← e.injective.eq_iff,he,map_one]

variable {U : Subgroup G} [U.Normal] (z : Projection U n)
    (t : List U) (ht : listGroup t = ⊤) (s : List G) (hs : listGroup s = ⊤)

def extend : Option (Projection G n) :=
  if hw : Extension.works z.p z.domain t s then
    let he := (Extension.works_iff z.p z.onto z.domain t ht s hs).mp hw
    some { T := z.T, simple := z.simple, perfect := z.perfect, X := z.X
           degree := z.degree, domain := z.domain
           p := Extension.extend z.p z.onto z.domain t ht he
           onto := Extension.onto z.p z.onto z.domain t ht he }
  else none

theorem extend_sound (h : z.extend t ht s hs = some y) :
    ∀ x : U, z.p x = 1 → y.p x.val = 1 := by
  unfold extend at h
  split at h
  · cases h
    intro x hx
    exact (Extension.extend_eq _ _ _ _ _ _ x).trans hx
  contradiction

theorem extend_complete (q : G →* H) (h : z.Equivalent (q.comp U.subtype)) :
    ∃ w, z.extend t ht s hs = some w ∧ w.Equivalent q := by
  obtain ⟨e,he⟩ := h
  let f := e.symm.toMonoidHom.comp q
  have hf : ∀ x : U, f x.val = z.p x := fun x =>
    e.injective ((e.apply_symm_apply _).trans (he x).symm)
  have hw : Extension.possible z.p = ⊤ :=
    top_unique fun g _ => ⟨f g,Extension.possible_of_extension z.p f hf g⟩
  rw [extend,dite_eq_left ((Extension.works_iff z.p z.onto z.domain t ht s hs).mpr hw)]
  refine ⟨_,rfl,e,fun g => ?_⟩
  change e (Extension.extend z.p z.onto z.domain t ht hw g) = q g
  rw [Extension.unique _ _ _ _ _ _ f hf]
  exact e.apply_symm_apply _

end Projection

namespace Factor

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G]
    (x : Factor G (Fintype.card X)) (D : Domain G X)

def exposed : Exposure x.project (Fintype.card X) :=
  (D.restrict x.U).expose x.gens x.generated x.project x.onto x.low x.kernel

def sectionMap : Projection x.U (Fintype.card X) where
  T := (x.exposed D).A
  simple := by obtain ⟨e,_⟩ := (x.exposed D).simple; exact e.isSimpleGroup
  perfect := by
    obtain ⟨e,_⟩ := (x.exposed D).simple
    exact Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  X := (x.exposed D).X
  degree := (x.exposed D).degree
  domain := (x.exposed D).domain
  p := (x.exposed D).forward x.low (D.restrict x.U) x.kernel
  onto := (x.exposed D).forward_onto x.low (D.restrict x.U) x.kernel

theorem section_eq : (x.sectionMap D).Equivalent x.project := by
  obtain ⟨e,he⟩ := (x.exposed D).simple
  exact ⟨e,(x.exposed D).forward_eq x.low (D.restrict x.U) x.kernel e he⟩

variable (s : List G) (hs : listGroup s = ⊤)

def output := (x.sectionMap D).extend x.gens x.generated s hs

theorem output_above (y : Projection G (Fintype.card X))
    (h : x.output D s hs = some y) : x.B ≤ y.p.ker := by
  intro g hg
  let u : x.U := ⟨g,x.chief.strict.le hg⟩
  have hu : u ∈ (x.sectionMap D).p.ker := by
    rw [Projection.Equivalent.ker _ (x.section_eq D),x.projection_ker]
    exact hg
  exact Projection.extend_sound _ _ _ _ _ _ h u hu

theorem output_complete [IsSimpleGroup H] (q : G →* H) (hq : Surjective q)
    (h : Drops x.B x.U q) : ∃ y, x.output D s hs = some y ∧ y.Equivalent q := by
  obtain ⟨e,he⟩ := x.section_eq D
  obtain ⟨f,hf⟩ := h.identify hq x.chief
  exact Projection.extend_complete _ _ _ _ _ q ⟨e.trans f,fun g => (congrArg f (he g)).trans (hf g)⟩

end Factor
end GI.Height.Compute


