module

public import GIReduce.Vector.Affine.Assembly.Intersection
public import GIReduce.Vector.Affine.Assembly.Match

@[expose] public section

/-!
# Restoring a single coset constraint to the permutation cover

The correlated image and the independent allowed coset meet on the
short permutation domain. Paired sifting lifts that intersection and
includes all generators of the kernel on the original domain.
-/

namespace GI.Vector.Affine.Frame

open GI.Faithful GI.FiniteAlgebra.Transport

universe v
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,v} p P d) (f : N.G →* Perm m)

def all : GeneratorCoset N.G := ⟨N.gens,1⟩

theorem all_eq : N.all.solutions = Set.univ := by
  ext g
  change g * 1⁻¹ ∈ listGroup N.gens ↔ True
  rw [N.generated]
  exact iff_of_true (Subgroup.mem_top _) trivial

def image := N.all.project f

theorem image_eq : (N.image f).solutions = f '' N.all.solutions := N.all.project_correct _

variable [DecidableEq P]

def lifts : Lifts f (listGroup N.gens) :=
  Lifts.compute N.numbered.toPerm (MonoidHom.id _) N.numberedDomain.faithful
    Function.injective_id f N.gens

variable (E : Short.Engine)

def pull (c : GeneratorCoset (Perm m)) : Option (GeneratorCoset N.G) × ℕ :=
  let y := Short.run (N.image f) c E
  ((N.lifts f).pullAnswer 1 y.1,y.2)

theorem pull_exact (c : GeneratorCoset (Perm m)) :
    answers (N.pull f E c).1 = f ⁻¹' c.solutions := by
  let y := Short.run (N.image f) c E
  have he : answers y.1 = (f '' N.all.solutions) ∩ c.solutions :=
    (Short.exact _ _ E).trans (congrArg (· ∩ c.solutions) (N.image_eq f))
  have hs := (N.lifts f).pullAnswer_exact 1 y.1 (he.le.trans Set.inter_subset_left)
  change answers (N.pull f E c).1 = N.all.solutions ∩ f ⁻¹' answers y.1 at hs
  rw [hs,he,N.all_eq,Set.univ_inter]
  ext g
  exact ⟨fun h => h.2,fun h => ⟨⟨g,Set.mem_univ _,rfl⟩,h⟩⟩

def solve (a : Option (GeneratorCoset (Perm m))) : Option (GeneratorCoset N.G) × ℕ :=
  match a with
  | none => (none,0)
  | some c => N.pull f E c

theorem solve_exact (a : Option (GeneratorCoset (Perm m))) :
    answers (N.solve f E a).1 = f ⁻¹' answers a := by
  cases a with
  | none => rfl
  | some c => exact N.pull_exact f E c

end GI.Vector.Affine.Frame
