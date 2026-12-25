module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Stages

@[expose] public section

/-!
# Sequential intersection of the returned rows

The prefix of length zero is represented by an empty reply. The first
returned entry replaces it. Each later step uses binary intersection.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Faithful GI.RAM.ShortRead

open GI.Position.Batches.Coupling GI.Tables.Subset

variable {T X : Type} [Group T] (f : ∀ q : Coupling.Pair T, q.Reply)

private theorem snoc (a b : Tables.Subset.Result T) (l : List (Tables.Subset.Result T)) :
    (Coupling.combine a (l ++ [b])).run f =
      (meet ((Coupling.combine a l).run f) b).run f := by
  induction l generalizing a with
  | nil =>
    rw [List.nil_append,Coupling.combine,Coupling.combine,Query.run_bind]
    rfl
  | cons c l ih =>
    rw [List.cons_append,Coupling.combine,Query.run_bind,ih,Coupling.combine,Query.run_bind]

variable (l : List X) (p : X → Tables.Subset.Result T)

def state (k : ℕ) := (intersect ((l.take k).map p)).run f

theorem initial : state f l p 0 = none := by
  rw [state,List.take_zero,List.map_nil]
  rfl

theorem hold (k : ℕ) (hk : l.length ≤ k) : state f l p (k+1) = state f l p k := by
  rw [state,state,List.take_of_length_le hk,List.take_of_length_le (Nat.le_succ_of_le hk)]

theorem update (j : Fin l.length) :
    state f l p (j.val+1) =
      if j.val ≤ 0 then p (l.get j) else (meet (state f l p j.val) (p (l.get j))).run f := by
  rw [state,state,List.take_succ_eq_append_getElem j.isLt,List.map_append,
      List.map_singleton,List.get_eq_getElem]
  by_cases hj : j.val ≤ 0
  · rw [ite_eq_left hj]
    have e : l.take j.val = [] := by rw [Nat.eq_zero_of_le_zero hj,List.take_zero]
    rw [e,List.map_nil,List.nil_append]
    rfl
  rw [ite_eq_right hj]
  have len : ((l.take j.val).map p).length = j.val := by
    rw [List.length_map,List.length_take,min_eq_left j.isLt.le]
  cases e : (l.take j.val).map p with
  | nil => rw [e,List.length_nil] at len; exact False.elim (hj len.ge)
  | cons a t => exact snoc f _ _ _

theorem finish : state f l p l.length = (intersect (l.map p)).run f := by
  rw [state,List.take_length]

theorem bounded (hp : ∀ x, BudgetTest.Short (p x)) (k : ℕ) : BudgetTest.Short (state f l p k) := by
  apply intersect_short
  intro b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
  exact hp x

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join
