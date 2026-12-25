module

public import GIReduce.Query.Substitute
public import GIReduce.Bound.LogSquared.VectorEntry.Service

@[expose] public section

/-!
# Accounting for the actual ordered comparisons and the attached table
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

universe n
variable {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (reply (F := R) (c := c) (w := l) (u := t)) x}
    {I α β : Type} {Reply : I → Type} {m : ℕ} {test : β → Prop}

structure Batch (go : B.Calls (reply (F := R) (c := c) (w := l) (u := t)) x)
    (Reply : I → Type) where
  good : ∀ a, Reply a → Prop
  mass : I → ℕ
  piece : ∀ a, Wide.Fragment go (Reply a) (good a) True (mass a) 0 0 0

namespace Batch

variable (D : Batch go Reply) (q : Query Reply α) (f : Inputs R c l t)

def apply (a : I) := (D.piece a).body
def answer := Query.induced D.apply f
def trace := q.requests (D.answer f)
def visits := (D.trace q f).flatMap fun a => (D.piece a).visits f

theorem valid (hf : Checks f (q.substitute D.apply))
    (hr : ∀ y ∈ D.visits q f, Checks f (go y) → B.Good (B.next x y) ((go y).run f)) :
    ∀ a ∈ D.trace q f, D.good a (D.answer f a) := by
  unfold Checks at hf
  rw [Query.requests_substitute] at hf
  intro a ha
  exact (D.piece a).valid f True.intro
    (fun y hy => hf y (List.mem_flatMap.mpr ⟨a,ha,hy⟩))
    (fun y hy => hr y (List.mem_flatMap.mpr ⟨a,ha,hy⟩))

private theorem flatten {J : Type*} (r : I → List J) (v : I → ℕ) (p : J → ℕ)
    (h : ∀ a, v a ≤ 0 + ((r a).map p).sum) (L : List I) :
    (L.map v).sum ≤ ((L.flatMap r).map p).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
    exact Nat.add_le_add (by simpa using h a) ih

theorem cost :
    (q.substitute D.apply).localCost f ≤ q.localCost (D.answer f) +
      ((D.visits q f).map (fun y => (go y).localCost f)).sum := by
  rw [Query.localCost_substitute]
  exact Nat.add_le_add_left (flatten _ _ _ (fun a => (D.piece a).localCost f True.intro)
    (D.trace q f)) _

theorem requests :
    ((q.substitute D.apply).requests f).length ≤
      ((D.visits q f).map (fun y => ((go y).requests f).length)).sum := by
  rw [Query.requests_substitute,List.length_flatMap]
  exact flatten _ _ _ (fun a => (D.piece a).requests f True.intro) (D.trace q f)

end Batch

end GI.LogSquared.Wide.VectorEntry
end
