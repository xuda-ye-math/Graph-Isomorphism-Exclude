module

public import GIMachine.First.Wreath.Greedy.Search
public import GIMachine.First.Align.Raw

@[expose] public section

/-!
# A bounded forward version of the recursive matching walk

The order of the free slots is significant. The list searched at
iteration i is the suffix obtained by dropping i original positions.
-/

namespace GI.RAM.First.Blocks.Greedy

open GI.Tables GI.Faithful

variable {q : ℕ}

abbrev Edge (q : ℕ) := Fin q → Fin q → Bool

def step (edge : Edge q) (i : Fin q) (π : Perm q) :=
  (((List.finRange q).drop i.val).find? (fun j => edge i (π j))).map
    (fun j => π * Equiv.swap i j)

def rounds (edge : Edge q) : ℕ → Option (Perm q)
  | 0 => some 1
  | i+1 => if h : i < q then (rounds edge i).bind (step edge ⟨i,h⟩) else none

theorem step_walk (edge : Edge q) (i : Fin q) (π : Perm q) :
    (step edge i π).bind (Matching.walk edge ((List.finRange q).drop (i.val+1))) =
      Matching.walk edge ((List.finRange q).drop i.val) π := by
  have hi : i.val < (List.finRange q).length := by simp
  have e : (List.finRange q)[i.val] = i := by simp
  rw [step,List.drop_eq_getElem_cons hi,e,Matching.walk,Option.bind_map]
  rfl

theorem remaining (edge : Edge q) (i : ℕ) (hi : i ≤ q) :
    (rounds edge i).bind (Matching.walk edge ((List.finRange q).drop i)) =
      Matching.walk edge (List.finRange q) 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rounds,dite_eq_left (show i < q from hi),← ih (by omega)]
    cases rounds edge i with
    | none => rfl
    | some π => exact step_walk edge ⟨i,hi⟩ π

theorem rounds_eq (edge : Edge q) :
    rounds edge q = Matching.walk edge (List.finRange q) 1 := by
  have e := remaining edge q le_rfl
  rw [List.drop_eq_nil_of_le (by simp)] at e
  rw [← e]
  cases rounds edge q <;> rfl

structure Instance where
  degree : ℕ
  arity : ℕ
  input : Raw degree arity

def Instance.edge (v : Instance) : Edge v.arity :=
  fun i j => (v.input.cells i j).isSome

def Instance.result (v : Instance) := rounds v.edge v.arity

def source {s q : ℕ} (t : Raw s q) : Instance := ⟨s,q,t⟩

theorem result_eq {G : Type} [Group G] {s d n m : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a : Fin m) (c : Fin n → Fin n → Answer G)
    (u : G) :
    (source (raw R p a c u)).result = (p.grid a c u).find := by
  have h : (source (raw R p a c u)).edge = (p.grid a c u).edge := by
    funext i j
    exact Option.isSome_map
  rw [Instance.result,rounds_eq,h]
  rfl

end GI.RAM.First.Blocks.Greedy
