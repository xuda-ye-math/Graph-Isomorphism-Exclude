module

public import GIReduce.Abelian.Preliminary.Cover.Graph

@[expose] public section

/-!
# Tests and pullbacks entirely in the original chart

Saturating the two sides produces full preimages of the projected
inputs. A successful answer is pulled back inside a chosen original
coset by the graph sifter. None of the computational arguments is
a quotient element or a faithful action of the quotient.
-/

namespace GI.Abelian.Preliminary.Cover

open GI.Faithful GI.FiniteAlgebra.Transport Subgroup

variable {H : Type} [Group H] {P : Type*} [Group P] (f : H →* P)
    (N : List H) (S T : GeneratorCoset H)

def saturate : GeneratorCoset H := ⟨S.generators ++ N,S.rep⟩

def question : Test H := ⟨saturate N S,saturate N T⟩

theorem saturate_exact (hN : listGroup N = f.ker) :
    (saturate N S).solutions = f ⁻¹' (f '' S.solutions) := by
  rw [saturate,GeneratorCoset.solutions,GeneratorCoset.solutions,project_coset,
    listGroup_append,hN,lift_coset,Subgroup.comap_map_eq]

theorem graph_coset (hN : listGroup N = f.ker) :
    RightSet (listGroup (graph S.generators N)) (S.rep,S.rep) =
      pairedSet f S.solutions Set.univ := by
  rw [graph_exact f _ _ hN]
  ext ⟨x,y⟩
  change ((x*S.rep⁻¹ ∈ listGroup S.generators ∧ y*S.rep⁻¹ ∈ (⊤ : Subgroup H)) ∧
    f (x*S.rep⁻¹) = f (y*S.rep⁻¹)) ↔
      x*S.rep⁻¹ ∈ listGroup S.generators ∧ y ∈ Set.univ ∧ f x = f y
  simp only [Subgroup.mem_top,Set.mem_univ,and_true,true_and,map_mul,mul_left_inj]

theorem graph_image (hN : listGroup N = f.ker) :
    (MonoidHom.snd H H) '' RightSet (listGroup (graph S.generators N)) (S.rep,S.rep) =
      f ⁻¹' (f '' S.solutions) := by
  rw [graph_coset f N S hN]
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p.1,hp.1,hp.2.2⟩
  rintro ⟨y,hy,he⟩
  exact ⟨(y,x),⟨hy,Set.mem_univ _,he⟩,rfl⟩

variable {n : ℕ} (u : H →* Perm n) (hu : Function.Injective u)

def align (a : Option (GeneratorCoset H)) :=
  (lift S.generators N u hu).pullAnswer (S.rep,S.rep) a

theorem align_exact (hN : listGroup N = f.ker) (a : Option (GeneratorCoset H))
    (ha : answers a ⊆ f ⁻¹' (f '' S.solutions)) :
    answers (align N S u hu a) = pairedSet f S.solutions (answers a) := by
  rw [← graph_image f N S hN] at ha
  have h := (lift S.generators N u hu).pullAnswer_exact (S.rep,S.rep) a ha
  rw [graph_coset f N S hN] at h
  refine h.trans ?_
  ext p
  exact ⟨fun hx => ⟨hx.1.1,hx.2,hx.1.2.2⟩,fun hx => ⟨⟨hx.1,Set.mem_univ _,hx.2.2⟩,hx.2.1⟩⟩

def filter (a : Option (GeneratorCoset H)) := exit (align N T u hu a)

theorem filter_exact (hN : listGroup N = f.ker) (a : Option (GeneratorCoset H))
    (ha : (question N S T).Correct a) :
    answers (filter N T u hu a) = T.solutions ∩ f ⁻¹' (f '' S.solutions) := by
  change answers a = (saturate N S).solutions ∩ (saturate N T).solutions at ha
  rw [saturate_exact f N S hN,saturate_exact f N T hN] at ha
  rw [filter,exit_exact,align_exact f N T u hu hN a (ha ▸ Set.inter_subset_right),ha]
  ext x
  constructor
  · rintro ⟨p,⟨hp,⟨hs,_⟩,he⟩,rfl⟩
    exact ⟨hp,show f p.1 ∈ f '' S.solutions from he.symm ▸ hs⟩
  rintro ⟨hx,hs⟩
  exact ⟨(x,x),⟨hx,⟨hs,x,hx,rfl⟩,rfl⟩,rfl⟩

end GI.Abelian.Preliminary.Cover
