module

public import GIMachine.Window.Square
public import GIReduce.Bound.Window.Packet

@[expose] public section

/-!
# Every returned table is a square

The entire intersection is an image under a single injective map.
The representative belongs to that image and so does each generator,
since the subgroup consists of quotients of solutions. This gives
exact table identities before the generator compression step.
-/

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window

private theorem list_preimage {A B : Type*} (f : A → B) (s : List B)
    (h : ∀ b ∈ s, b ∈ Set.range f) : ∃ t : List A, t.map f = s := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons b bs ih =>
    obtain ⟨a,ha⟩ := h b (List.mem_cons_self ..)
    obtain ⟨t,ht⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨a::t,by rw [List.map_cons,ha,ht]⟩

private theorem coset_preimage {G H : Type*} [Group G] [Group H] (f : G →* H)
    (r : Option (GeneratorCoset H))
    (h : (GeneratorCoset.interpret r).solutions ⊆ Set.range f) :
    ∃ t : Option (GeneratorCoset G), t.map (GeneratorCoset.project f) = r := by
  cases r with
  | none => exact ⟨none,rfl⟩
  | some b =>
    obtain ⟨u,hu,hg,_⟩ := lift_coset_inside_image f (listGroup b.generators) b.rep h
    obtain ⟨t,ht⟩ := list_preimage f b.generators fun _ hx => hg (Subgroup.subset_closure hx)
    exact ⟨some ⟨t,u⟩,by rw [Option.map_some,GeneratorCoset.project,ht,hu]⟩

variable {d : ℕ} (x : Input d)

def diagonalAction := (square x.degree).comp x.cover.group.subtype

theorem diagonal_image {r : (task x).Reply} (hr : (task x).Valid r) :
    (GeneratorCoset.interpret r).solutions = diagonalAction x '' x.target := by
  ext u
  rw [target x hr]
  constructor
  · rintro ⟨⟨⟨g,h⟩,hg,rfl⟩,hm⟩
    have he : g = h := (matches_iff x (g,h)).mp hm
    subst h
    exact ⟨g,(source_iff x _).mp hg,rfl⟩
  rintro ⟨g,hg,rfl⟩
  exact ⟨⟨(g,g),(source_iff x _).mpr hg,rfl⟩,(matches_iff x (g,g)).mpr rfl⟩

def expand {n : ℕ} (a : Option (GeneratorCoset (Table n))) :=
  a.map (GeneratorCoset.project (square n))

theorem expanded {r : (task x).Reply} (hr : (task x).Valid r) :
    ∃ t : x.Reply, expand (x.numberedReply t) = r ∧
      (GeneratorCoset.interpret t).solutions = x.target ∧
      ∀ z, t = some z → z.generators.length ≤ 2*(task x).n*(2*(task x).n) := by
  have him := diagonal_image x hr
  obtain ⟨t,ht⟩ := coset_preimage (diagonalAction x) r
    (him ▸ Set.image_subset_range _ _)
  have he : expand (x.numberedReply t) = r := by
    cases t with
    | none => exact ht
    | some a =>
      simp only [expand,Internal.numberedReply,Option.map_some,GeneratorCoset.project,List.map_map]
      exact ht
  rw [← ht,projected_solutions] at him
  have hi : Function.Injective (diagonalAction x) :=
    (square_injective _).comp x.cover.group.subtype_injective
  refine ⟨t,he,(Set.image_injective.mpr hi) him,?_⟩
  rintro z rfl
  have hc := hr.2 (z.project (diagonalAction x)) ht.symm
  rwa [GeneratorCoset.project,List.length_map] at hc

end GI.RAM.Window
