module

public import GIReduce.Algebra.Finite.Cost.Assembly.Merge

@[expose] public section

/-!
# Lifting children from their cosets and merging their actual answers
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Assembly

open PermutationProgram Position.Batches

variable {G P : Type*} [Group G] (K : Subgroup G)

def shift (w : G) (a : Option (GeneratorCoset K)) : Plan G P (Option (GeneratorCoset G)) :=
  match a with
  | none => .done none
  | some v => (mul v.rep.val w).bind fun g => .done (some ⟨v.generators.map K.subtype,g⟩)

variable (xs : List P) (ws : List G) (kids : G → Option (GeneratorCoset K))

def together [Fintype P] : Plan G P (Option (GeneratorCoset G)) :=
  (collect (fun w => shift K w (kids w)) ws).bind fun l => (merged l).bind (finish xs)

def branchUnits (d b m : ℕ) := m + (m*2 + (m*(d*d+1))*compressionRate d b)

variable [DecidableEq G] [DecidableEq P] (ρ : RightAction G P)

theorem shift_spec (w : G) (a : Option (GeneratorCoset K)) :
    Computes ρ (shift K w a) (Result.shift K.subtype w a) 1 := by
  cases a with
  | none => exact Computes.ret _ _ _
  | some v =>
    exact (Computes.mul ρ v.rep.val w).thenRet
      (fun g => some (⟨v.generators.map K.subtype,g⟩ : GeneratorCoset G))

variable [Fintype P] (hf : Function.Injective ρ.toPerm) (hx : ∀ x, x ∈ xs)
    {b m : ℕ} (hb : xs.length ≤ b) (hm : ws.length ≤ m) (hs : ∀ w, SmallAnswer P (kids w))

include hf hx hb hm hs in
theorem together_spec :
    let raw := GeneratorCoset.merge (ws.map fun w => Result.shift K.subtype w (kids w))
    Computes ρ (together K xs ws kids) (compressedAnswer ρ xs raw)
      (branchUnits (Fintype.card P) b m) := by
  intro raw
  refine ((collect_spec (fun w => shift_spec K ρ w (kids w)) ws).relax
    ((Nat.mul_one _).le.trans hm)).bind ?_
  have hl : (ws.map fun w => Result.shift K.subtype w (kids w)).length ≤ m :=
    (List.length_map ..).le.trans hm
  refine (merged_spec ρ _ hl).bind ?_
  refine finish_spec ρ hf xs hx hb _ (merged_size _ hl ?_)
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  exact of_small (shifted_short K.subtype w (hs w))

variable {p : ℕ} [Fact p.Prime] (N : Frame p P)

omit [DecidableEq G] in
theorem gather_eq {S : Set N.G} {extra a cap : ℕ} (s : List N.G)
    (hi : (listGroup s).index ≤ cap) (hc : TernaryClosed S)
    (solve : ∀ w, Result {g : listGroup s | g.val * w ∈ S} extra a) :
    let reps := transversals N.gens cap N.π N.points N.faithful N.full s
    (N.branch s hi hc solve).answer =
      GeneratorCoset.merge (reps.map fun w =>
        Result.shift (listGroup s).subtype w (solve w).answer) := by
  intro reps
  change GeneratorCoset.merge ((reps.map (Result.collect (listGroup s) solve)).map Prod.fst) = _
  rw [List.map_map]
  rfl

end GI.FiniteAlgebra.Dispatch.Cost.Assembly
