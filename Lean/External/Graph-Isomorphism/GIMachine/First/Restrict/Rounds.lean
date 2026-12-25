module

public import GIMachine.First.Restrict.Keep
public import GIMachine.First.Restrict.Letters

@[expose] public section

/-!
# Orbit rounds on the transmitted columns

The iteration stores only row numbers. Every list is the image of the
corresponding group transversal, including its order, and every stage
has a quadratic unary encoding bound.
-/

namespace GI.RAM.First.Restrict

open Tables

def expand (t : Packet) (xs : List ℕ) := xs ++ xs.flatMap (children t)

def rounds (t : Packet) (i : ℕ) : ℕ → List ℕ
  | 0 => [i]
  | k+1 => distinct (expand t (rounds t i k))

def roster (t : Packet) (i : ℕ) := rounds t i t.rows

theorem expand_length (t : Packet) (xs : List ℕ) :
    (expand t xs).length = xs.length * (1 + 2*t.body.1.length) := by
  rw [expand, List.length_append, List.length_flatMap]
  simp [children_length, Nat.mul_add]

variable {G : Type} [Group G] {d p : ℕ} (R : Faithful.Numbered d p G) (t : Tables.Input G)
    (i : Fin t.rows)

theorem expand_eq (l : List G) :
    expand (t.packet R) (l.map (fun g => (t.action.act i g).val)) =
      (Sift.expand R.gens l).map (fun g => (t.action.act i g).val) := by
  simp only [expand, Sift.expand, List.map_append, List.flatMap_map, List.map_flatMap,
    children_eq, List.map_map, Function.comp_def, RightAction.act_mul]

theorem rounds_eq (k : ℕ) :
    rounds (t.packet R) i.val k =
      (Sift.stages t.action i R.gens k).map (fun g => (t.action.act i g).val) := by
  induction k with
  | zero => simp [rounds, Sift.stages]
  | succ k ih => rw [rounds, ih, expand_eq, distinct_prune, Sift.stages]

def limit (n : ℕ) := n+1+n*n

theorem rounds_length (k : ℕ) :
    (Codec.nat.list.put (rounds (t.packet R) i.val k)).length ≤ limit t.rows := by
  rw [rounds_eq]
  let l := (Sift.stages t.action i R.gens k).map (fun g => (t.action.act i g).val)
  have hl : l.length ≤ t.rows := by
    rw [show l.length = (Sift.stages t.action i R.gens k).length from List.length_map _,
      ← Sift.reached_card]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (Sift.reached t.action i R.gens k)
  have he : ∀ a ∈ l, (Codec.nat.put a).length ≤ t.rows := by
    intro a ha
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    rw [Codec.nat_length]
    exact (t.action.act i g).isLt
  exact (Codec.nat.list_length_le l t.rows he).trans
    (Nat.add_le_add (Nat.add_le_add_right hl 1) (Nat.mul_le_mul_right _ hl))

def listAt := Roster.orbit t.action R.gens R.generated i

theorem roster_eq :
    roster (t.packet R) i.val = (listAt R t i).points.map Fin.val := by
  simp only [roster, rounds_eq, listAt, Roster.orbit, Sift.orbitReps, Fintype.card_fin, List.map_map]
  rfl

theorem roster_length : (roster (t.packet R) i.val).length = (t.orbit R i).rows := by
  rw [roster_eq, List.length_map]
  rfl

end GI.RAM.First.Restrict
