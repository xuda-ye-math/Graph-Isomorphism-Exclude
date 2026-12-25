module

public import GITheory.LogSquared.Classical.Spanning

@[expose] public section

/-!
# Scanning rows of projectors on an ambient spanning list
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement


variable {G E : Type*} [Group G] [Group E]

open Module
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [DecidableEq M]

def hit (s : List M) (A : Module.End K M) : Bool :=
  s.any (fun x => decide (A x ≠ 0))

theorem hit_iff (s : List M) (A : Module.End K M) :
    hit s A = true ↔ ∃ x ∈ s, A x ≠ 0 := by simp [hit]

def scan : List (List (Module.End K M)) → List M → List M
  | [], s => s
  | row :: rows, s =>
    match row.find? (hit s) with
    | none => s
    | some A => scan rows (s.map A)

theorem scan_length (R : List (List (Module.End K M))) (s : List M) :
    (scan R s).length = s.length := by
  induction R generalizing s with
  | nil => rfl
  | cons row rows ih =>
    rw [scan]
    split
    · rfl
    rw [ih,List.length_map]

variable {V : Type*} [AddCommGroup V] [Module K V] [DecidableEq V]

theorem scan_natural (i : V →ₗ[K] M) (hi : Function.Injective i)
    {R : List (List (Module.End K M))} {S : List (List (Module.End K V))}
    (hr : List.Forall₂ (List.Forall₂ (fun A B => ∀ x, A (i x) = i (B x))) R S)
    (s : List V) : scan R (s.map i) = (scan S s).map i := by
  induction hr generalizing s with
  | nil => rfl
  | @cons r t R S e _ ih =>
    rw [scan,scan]
    induction e with
    | nil => rfl
    | @cons a b u v ha _ ih' =>
      have he : hit (s.map i) a = hit s b := by
        apply Bool.eq_iff_iff.mpr
        have hz (x : V) : i x = 0 ↔ x = 0 := by rw [← map_zero i,hi.eq_iff]
        simp [hit_iff,ha,hz]
      simp only [List.find?_cons,he]
      cases hit s b with
      | false => exact ih'
      | true => simpa only [List.map_map,Function.comp_def,ha] using ih (s.map b)

end GI.LogSquared.Classical.Polar
