module

public import GIReduce.Vector.Affine.Principal.Quartic.Images
public import GITheory.Group.Services.Search.Small

@[expose] public section

/-!
# Searching a small faithful image

The right regular traversal fixes the order of the candidates. Every
successful candidate supplies one singleton coset. After merging, the
first success is the chosen representative, including when the image
is trivial. The test is performed on an actual lift of each candidate.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Letters

open GI.Vector.Affine GI.FiniteAlgebra.Transport

section Search

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (s : List G) (S : Set G)

def listing := Sift.orbitReps (Service.right G) 1 s

theorem complete (hs : listGroup s = ⊤) (g : G) : g ∈ listing s := by
  obtain ⟨r,hr,he⟩ := Sift.orbitReps_complete (Service.right G) 1 s
    (show g ∈ listGroup s by rw [hs]; exact Subgroup.mem_top _)
  exact (show r = g from mul_left_cancel he) ▸ hr

open scoped Classical in
def selected (l : List G) := l.filter fun g => decide (g ∈ S)

def branches (l : List G) := (selected S l).map fun g => (⟨[],g⟩ : GeneratorCoset G)

omit [Fintype G] [DecidableEq G] in
theorem union_eq (l : List G) (hl : ∀ g, g ∈ l) :
    (⋃ a ∈ branches S l, a.solutions) = S := by
  classical
  have singleton (g h : G) : h ∈ (⟨[],g⟩ : GeneratorCoset G).solutions ↔ h = g := by
    change h * g⁻¹ ∈ listGroup ([] : List G) ↔ _
    simp [listGroup,mul_inv_eq_one]
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨a,ha,hg⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    rw [(singleton x g).mp hg]
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro hg
    exact ⟨⟨[],g⟩, List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨hl g,decide_eq_true hg⟩,rfl⟩,
      (singleton g g).mpr rfl⟩

def search := GeneratorCoset.mergeSuccesses (branches S (listing s))

theorem search_exact (hs : listGroup s = ⊤) (hc : TernaryClosed S) :
    answers (search s S) = S := by
  have he := union_eq S (listing s) (complete s hs)
  exact (GeneratorCoset.mergeSuccesses_correct _ (he.symm ▸ hc)).trans he

end Search

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (C : M.LetterCover) (v w : M.V)

def accepted : Set C.letters.Product :=
  {g | (C.lifts.pick g).val ∈ M.projectiveSet v w}

theorem accepted_eq : accepted C v w = answers (C.imageAnswer v w) := by
  ext g
  have h := (C.image_exact v w).1 (C.lifts.pick g)
  rw [C.lift_exact] at h
  exact h.symm

def images : GI.Vector.Affine.Frame.Images where
  run C v w := search C.input.generators (accepted C v w)
  correct C v w := by
    apply (search_exact _ _ C.input.generated _).trans (accepted_eq C v w)
    exact (ternary_iff_cosetAnswer _).mpr
      ⟨GeneratorCoset.interpret (C.imageAnswer v w), (accepted_eq C v w).symm⟩

end GI.RAM.First.Quartic.Inflation.Affine.Letters
