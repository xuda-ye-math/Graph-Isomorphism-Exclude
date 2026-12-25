module

public import GIReduce.Algebra.Finite.Multiplicative
public import GIReduce.Algebra.Finite.Selection.Image

@[expose] public section

/-!
# Intersecting kernels of cyclic characters

Use the verified multiplicative preimage calculation at the identity
and restrict the next character to the computed subgroup. Every output
list is compressed on the same faithful permutation domain.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Transport Subgroup

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    {H : Type*} [CommGroup H] [DecidableEq H] (N : Frame p P)

def fiber (χ : N.G →* H) : Option (GeneratorCoset N.G) :=
  multiplicative N.π N.points (N.gens.map fun x => (x,χ x)) 1

def kernel (χ : N.G →* H) : List N.G :=
  match N.fiber χ with
  | none => []
  | some b => b.generators

theorem kernel_length (χ : N.G →* H) :
    (N.kernel χ).length ≤ Nat.card P * Nat.card P := by
  rw [kernel]
  split
  · exact Nat.zero_le _
  next b hb => exact multiplicative_length _ _ _ _ N.faithful N.full hb

def impose (s : List N.G) (χ : N.G →* H) : List N.G :=
  let M := N.restrict s
  let t : List (listGroup s) := M.kernel (χ.comp (listGroup s).subtype)
  t.map (listGroup s).subtype

def kernels : List (N.G →* H) → List N.G
  | [] => N.compact N.gens
  | χ :: cs => N.impose (kernels cs) χ

theorem kernels_length (cs : List (N.G →* H)) :
    (N.kernels cs).length ≤ Nat.card P * Nat.card P := by
  cases cs with
  | nil => exact N.compact_length _
  | cons χ cs =>
    let s := N.kernels cs
    let t : List (listGroup s) := (N.restrict s).kernel (χ.comp (listGroup s).subtype)
    change (t.map (listGroup s).subtype).length ≤ _
    rw [List.length_map]
    exact kernel_length (N.restrict (N.kernels cs)) (χ.comp (listGroup (N.kernels cs)).subtype)

variable [Finite H] [IsCyclic H]

theorem fiber_exact (χ : N.G →* H) :
    answers (N.fiber χ) = RightSet χ.ker 1 := by
  refine (multiplicative_correct N.π N.points (N.gens.map fun x => (x,χ x))
    1 N.faithful N.full χ ?_ ?_).trans ?_
  · intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rfl
  · simpa [Function.comp_def] using N.generated
  · ext x
    rw [mem_rightSet,inv_one,mul_one]
    rfl

theorem kernel_eq (χ : N.G →* H) : listGroup (N.kernel χ) = χ.ker := by
  have he := N.fiber_exact χ
  rw [kernel]
  cases hb : N.fiber χ with
  | none =>
    rw [hb] at he
    exact False.elim (show (1 : N.G) ∈ answers (none : Option (GeneratorCoset N.G)) from
      he.symm ▸ mem_rightSet_self _ _)
  | some b =>
    rw [hb] at he
    exact ((rightSet_eq_iff _ _ b.rep (1 : N.G)).mp he).1

theorem impose_iff (s : List N.G) (χ : N.G →* H) (x : N.G) :
    x ∈ listGroup (N.impose s χ) ↔ x ∈ listGroup s ∧ χ x = 1 := by
  let f := (listGroup s).subtype
  have he : listGroup (N.impose s χ) = (χ.comp f).ker.map f := by
    let t : List (listGroup s) := (N.restrict s).kernel (χ.comp f)
    change listGroup (t.map f) = _
    rw [listGroup_map]
    exact congrArg (Subgroup.map f) ((N.restrict s).kernel_eq (χ.comp f))
  rw [he]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,hy⟩
  · rintro ⟨h,hx⟩
    exact ⟨⟨x,h⟩,hx,rfl⟩

theorem kernels_iff (cs : List (N.G →* H)) (x : N.G) :
    x ∈ listGroup (N.kernels cs) ↔ ∀ χ ∈ cs, χ x = 1 := by
  induction cs with
  | nil => simp [kernels,N.compact_eq,N.generated]
  | cons χ cs ih => rw [kernels,N.impose_iff,ih,List.forall_mem_cons,and_comm]

end GI.FiniteAlgebra.Dispatch.Frame
