module

public import GIReduce.Bound.Window.Product
public import GIReduce.Bound.Intersection.Numbered

@[expose] public section

/-!
# Returning the full intersection from the binary string answer

Sift the correlated answer inside the original product subgroup.
Projection onto a single coordinate is safe only after imposing
diagonal agreement. The final list is shortened on the original
permutation domain.
-/

namespace GI.Faithful.Window

variable {d : ℕ} (x : Input d)

def restricted : Lifts (action x) (listGroup (source x).generators) :=
  Lifts.compute (Wreath.square x.cover.group.subtype) (MonoidHom.id _)
    (Wreath.square_injective _ x.cover.group.subtype_injective) Function.injective_id
    (action x) (source x).generators

def lift (r : (task x).Reply) : Option (GeneratorCoset (Pair x)) :=
  (restricted x).pullAnswer (source x).rep r

theorem lift_exact (r : (task x).Reply) (hr : (task x).Valid r) (g : Pair x) :
    g ∈ (GeneratorCoset.interpret (lift x r)).solutions ↔
      g.1 ∈ x.left.solutions ∧ g.2 ∈ x.right.solutions ∧ g.1 = g.2 := by
  have hs : (GeneratorCoset.interpret r).solutions ⊆ (action x) '' (source x).solutions :=
    fun u hu => ((target x hr u).mp hu).1
  rw [lift,Lifts.pullAnswer_exact _ _ _ hs]
  change g ∈ (source x).solutions ∧ action x g ∈ (GeneratorCoset.interpret r).solutions ↔ _
  rw [target _ hr,matches_iff]
  constructor
  · exact fun h => ⟨((source_iff x g).mp h.1).1,((source_iff x g).mp h.1).2,h.2.2⟩
  rintro ⟨ha,hb,hg⟩
  have h := (source_iff x g).mpr ⟨ha,hb⟩
  exact ⟨h,Set.mem_image_of_mem _ h,hg⟩

def first (r : (task x).Reply) : x.Reply :=
  (lift x r).map (GeneratorCoset.project (MonoidHom.fst _ _))

theorem first_exact (r : (task x).Reply) (hr : (task x).Valid r) :
    (GeneratorCoset.interpret (first x r)).solutions = x.target := by
  rw [first,projected_solutions]
  ext g
  constructor
  · rintro ⟨⟨u,v⟩,hu,rfl⟩
    obtain ⟨hl,hr,he⟩ := (lift_exact x r hr (u,v)).mp hu
    change u = v at he
    exact ⟨hl,show u ∈ x.right.solutions from he.symm ▸ hr⟩
  rintro ⟨hl,hg⟩
  exact ⟨(g,g),(lift_exact x r hr (g,g)).mpr ⟨hl,hg,rfl⟩,rfl⟩

def restore (r : (task x).Reply) : x.Reply :=
  (first x r).map fun a => ⟨x.domain.reduce a.generators,a.rep⟩

theorem restore_good (r : (task x).Reply) (hr : (task x).Valid r) : x.Good (restore x r) := by
  have hs := first_exact x r hr
  unfold restore
  cases he : first x r with
  | none =>
    rw [he] at hs
    exact ⟨hs,fun _ h => by contradiction⟩
  | some a =>
    rw [he] at hs
    refine ⟨?_,?_⟩
    · change RightSet (listGroup (x.domain.reduce a.generators)) a.rep = _
      rw [x.domain.reduce_eq]
      exact hs
    · intro b hb
      cases Option.some.inj hb
      simpa only [Fintype.card_fin] using x.domain.reduce_bound a.generators

end GI.Faithful.Window
