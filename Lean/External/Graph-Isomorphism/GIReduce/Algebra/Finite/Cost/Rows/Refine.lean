module

public import GIReduce.Algebra.Finite.Cost.Rows.Eliminate
public import GIReduce.Query.Substitute

@[expose] public section

/-!
# Replacing a composed probe by an actual dialogue

The syntactic mask records that every probe in a projection uses its
given equation. The replacement can therefore be selected once per
equation, without comparing functions. This covers adaptive scans and
all outcomes of a zero test.
-/

namespace GI.FiniteAlgebra.RowProgram

universe u v w z

variable {Q : Type u} {R : Q → Type v} {α : Type w}

def Uses (a : Q → Prop) : Query R α → Prop
  | .done _ => True
  | .charge _ p => Uses a p
  | .ask q k => a q ∧ ∀ r, Uses a (k r)

namespace Uses

variable {a : Q → Prop} {t : Query R α}

theorem bind {β : Type*} (ht : Uses a t) {g : α → Query R β} (hg : ∀ x, Uses a (g x)) :
    Uses a (t.bind g) := by
  induction t with
  | done x => exact hg x
  | charge _ _ ih => exact ih ht
  | ask q k ih =>
    rw [Uses] at ht
    exact ⟨ht.1,fun r => ih r (ht.2 r)⟩

variable {U : Type*} {S : U → Type*} (solve : ∀ q, Query S (R q))
    (src : ∀ q, R q) (dst : ∀ u, S u)

theorem replace (ht : Uses a t) (b : ℕ)
    (hs : ∀ q, a q → (solve q).run dst = src q ∧ ((solve q).requests dst).length ≤ b) :
    (t.substitute solve).run dst = t.run src ∧
    ((t.substitute solve).requests dst).length ≤ (t.requests src).length * b := by
  induction t with
  | done x => exact ⟨rfl,Nat.zero_le _⟩
  | charge _ _ ih => exact ih ht
  | ask q k ih =>
    rw [Uses] at ht
    obtain ⟨he,hb⟩ := hs q ht.1
    rw [Query.substitute,Query.run_bind,Query.requests_bind,he,
      Query.run,Query.requests,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact ⟨(ih _ (ht.2 _)).1,Nat.add_le_add (ih _ (ht.2 _)).2 hb⟩

end Uses

variable {K : Type u} {V : Type v}

def accepts (f : V → K) : Op K V → Prop
  | .probe g _ => g = f
  | _ => True

theorem pivot_uses (f : V → K) (xs : List V) : Uses (accepts f) (pivot f xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [pivot,Uses]
    refine ⟨rfl,fun _ => ⟨trivial,fun b => ?_⟩⟩
    dsimp only
    split
    · trivial
    · exact ih

theorem along_uses (f : V → K) (v : V) (xs : List V) :
    Uses (accepts f) (projectAlong f v xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [projectAlong,Uses]
    exact ⟨rfl,fun _ => ⟨trivial,fun _ => ⟨trivial,fun _ =>
      ih.bind (fun _ => trivial)⟩⟩⟩

theorem project_uses (f : V → K) (xs : List V) :
    Uses (accepts f) (project f xs) := by
  apply (pivot_uses f xs).bind
  rintro (_|y)
  · trivial
  · exact ⟨rfl,fun _ => ⟨trivial,fun _ => ⟨trivial,fun v => along_uses f v.down xs⟩⟩⟩

end GI.FiniteAlgebra.RowProgram
