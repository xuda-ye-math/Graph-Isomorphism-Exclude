module

public import GIE.Descent.Refine
public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Growth
public import GIReduce.Algebra.Finite.Smooth

@[expose] public section

/-! # Fixed-label tasks and a short state for the overgroup chain -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv
open GIE.Records (Weighted)

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

open GI.RAM.First.Quartic.Inflation GIE.Machine GI.RAM.First.Labels
open scoped Classical

structure Gap where
  b : ℕ
  theta : List (Map b)
  group : List (Map b)
  strict : listGroup theta < listGroup group

def Gap.input (q : Gap) :=
  Codec.nat.put q.b ++ pair ((Codec.permutation q.b).list.put q.theta)
    ((Codec.permutation q.b).list.put q.group)

structure Provider where
  mark : ∀ q : Gap, Stamp (listGroup q.group)
  contains : ∀ q, listGroup q.theta ≤ (mark q).fixes
  strict : ∀ q, (mark q).fixes < listGroup q.group
  run : Routine 0 (fun q : Gap => max 5 q.b) Gap.input (fun q => description (mark q))

structure Task where
  b : ℕ
  theta : List (Map b)
  X : List (Row b)
  Y : List (Row b)
  left : Live X
  right : Live Y

def Task.input (q : Task) :=
  Codec.nat.put q.b ++ pair ((Codec.permutation q.b).list.put q.theta)
    (pair (Wire.records Row.encode q.X) (Wire.records Row.encode q.Y))

def Task.solution (q : Task) := {g | Carries (listGroup q.theta) q.X q.Y g}

structure Node (q : Task) where
  gens : List (Map q.b)
  short : gens.length ≤ q.b*q.b
  large : listGroup q.theta ≤ listGroup gens
  fiber : Fiber {g | Carries (listGroup gens) q.X q.Y g} (q.b*q.b)

def setGroup (l : List (Map b)) (x : Row b) : Row b := {x with generators := l}

theorem convert_score (X : List (Row b)) (l : List (Map b)) (f : Map b) (k : Key b) :
    score (X.map (setGroup l)) f k = total X (name (listGroup l) f) k := by
  unfold score total
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,Labels.contribution,move_key,setGroup,name]
  by_cases v : (x.color,RightSet (listGroup l) (x.rep*f)) = k <;> simp [v]

theorem convert (l : List (Map b)) (X Y : List (Row b)) (f : Map b) :
    Matches (X.map (setGroup l)) (Y.map (setGroup l)) f ↔ Carries (listGroup l) X Y f := by
  simp only [Labels.Matches,convert_score,Carries,Equal]

namespace Task

variable (q : Task)

def ok := Carries ⊤ q.X q.Y 1

def seed : Candidate.Result q.b :=
  if q.ok then some ⟨GI.Tables.swaps q.b,1⟩ else none

theorem seed_exact :
    answers q.seed = {g | Carries (listGroup (GI.Tables.swaps q.b)) q.X q.Y g} := by
  rw [GI.Tables.swaps_generate]
  ext g
  change g ∈ answers q.seed ↔ Carries ⊤ q.X q.Y g
  rw [Carries.top]
  unfold seed
  split
  · next h =>
      change g * (1 : Map q.b)⁻¹ ∈ listGroup (GI.Tables.swaps q.b) ↔ q.ok
      rw [GI.Tables.swaps_generate]
      exact iff_of_true (Subgroup.mem_top _) h
  · next h => exact iff_of_false (Set.notMem_empty _) h

theorem swaps_len (b : ℕ) : (GI.Tables.swaps b).length ≤ b*b := by
  rw [GI.Tables.swaps_length,pow_two]

def start : Node q where
  gens := GI.Tables.swaps q.b
  short := swaps_len _
  large := by rw [GI.Tables.swaps_generate]; exact le_top
  fiber := ⟨q.seed,q.seed_exact,by
    intro z hz
    unfold seed at hz
    split at hz
    · rw [← Option.some.inj hz]; exact swaps_len _
    · contradiction⟩

end Task

namespace Node

variable {q : Task} (n : Node q)

def done := n.fiber.answer = none ∨ listGroup n.gens ≤ listGroup q.theta

theorem finished (h : n.done) : answers n.fiber.answer = q.solution := by
  rw [n.fiber.exact]
  ext g
  change Carries (listGroup n.gens) q.X q.Y g ↔ Carries (listGroup q.theta) q.X q.Y g
  refine ⟨fun v => ?_,fun u => u.up n.large⟩
  rcases h with e|e
  · exact False.elim ((n.fiber.witness.2.mp e) ⟨g,v⟩)
  · exact v.up e

def depth := Nat.log 2 (listGroup n.gens).index

theorem depth_le : n.depth ≤ q.b*q.b := by
  apply log_bound
  simpa only [Map,Nat.card_perm,Nat.card_fin] using (listGroup n.gens).index_dvd_card

end Node

end GIE.Descent
