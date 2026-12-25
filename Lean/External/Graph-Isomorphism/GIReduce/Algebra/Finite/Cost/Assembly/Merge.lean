module

public import GIReduce.Algebra.Finite.Cost.Assembly.Compress

@[expose] public section

/-!
# Charging generator assembly on successful branches
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Assembly

open PermutationProgram GeneratorCoset

variable {G P : Type*}

def translated (w : G) (z : GeneratorCoset G) : Plan G P (List G) :=
  (remove z.rep w).bind fun g => .done (g::z.generators)

def assemble : List (GeneratorCoset G) → Plan G P (Option (GeneratorCoset G))
  | [] => .done none
  | x::xs => (gather (translated x.rep) (x::xs)).bind fun s => .done (some ⟨s,x.rep⟩)

def merged (l : List (Option (GeneratorCoset G))) : Plan G P (Option (GeneratorCoset G)) :=
  assemble (l.filterMap id)

variable [Group G] {k b : ℕ}

theorem merge_length (l : List (GeneratorCoset G)) (w : G)
    (hl : ∀ z ∈ l, z.generators.length ≤ k) : (mergeList l w).length ≤ l.length*(k+1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons z l ih =>
    obtain ⟨hz,ht⟩ := List.forall_mem_cons.mp hl
    rw [mergeList,List.flatMap_cons,List.length_append,List.length_cons,List.length_cons,
      Nat.succ_mul,Nat.add_comm (l.length*(k+1))]
    exact Nat.add_le_add (Nat.succ_le_succ hz) (ih ht)

theorem merged_size (l : List (Option (GeneratorCoset G))) (hb : l.length ≤ b)
    (hl : ∀ a ∈ l, Sized k a) : Sized (b*(k+1)) (GeneratorCoset.merge l) := by
  have ht : ∀ z ∈ l.filterMap id, z.generators.length ≤ k := by
    intro z hz
    obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hz
    exact hl a ha z he
  have hm := (List.length_filterMap_le (f := id) (l := l)).trans hb
  unfold GeneratorCoset.merge
  cases he : l.filterMap id with
  | nil => intro z hz; contradiction
  | cons x xs =>
    rw [he] at ht hm
    intro z hz
    cases hz
    exact (merge_length _ _ ht).trans (Nat.mul_le_mul_right _ hm)

variable [DecidableEq G] [DecidableEq P] (ρ : RightAction G P)

theorem translated_spec (w : G) (z : GeneratorCoset G) :
    Computes ρ (translated w z) (z.rep*w⁻¹ :: z.generators) 2 :=
  (remove_spec ρ z.rep w).thenRet (·::z.generators)

theorem assemble_spec (l : List (GeneratorCoset G)) :
    Computes ρ (assemble l) (mergeSuccesses l) (l.length*2) := by
  cases l with
  | nil => exact Computes.ret _ _ _
  | cons x xs =>
    exact (gather_spec (translated_spec ρ x.rep) (x::xs)).thenRet
      (fun s => some (⟨s,x.rep⟩ : GeneratorCoset G))

theorem merged_spec (l : List (Option (GeneratorCoset G))) (hb : l.length ≤ b) :
    Computes ρ (merged l) (GeneratorCoset.merge l) (b*2) :=
  (assemble_spec ρ _).relax (Nat.mul_le_mul_right _ ((List.length_filterMap_le id l).trans hb))

end GI.FiniteAlgebra.Dispatch.Cost.Assembly
