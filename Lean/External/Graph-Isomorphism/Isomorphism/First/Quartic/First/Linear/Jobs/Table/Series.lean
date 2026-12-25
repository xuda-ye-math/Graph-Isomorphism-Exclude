module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Meet

@[expose] public section

/-!
# Ordered queries with an accumulator

The prefix computation identifies both the input at each index and its
actual request list. Factoring the concatenation into these lists keeps
every repeated occurrence and allows a handler to require validity only
of the questions reached on the original trace.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM.Regular.Layers

structure Series (Q : Type) (Reply : Q → Type) (A : Type) where
  n : ℕ
  initial : A
  step : Fin n → A → Query Reply A
  loop : List (Fin n) → A → Query Reply A
  nil : ∀ a, loop [] a = .done a
  cons : ∀ i l a, loop (i :: l) a = (step i a).bind (loop l)

namespace Series

variable {Q A : Type} {Reply : Q → Type} (x : Series Q Reply A) (f : ∀ q, Reply q)

abbrev all := x.loop (List.finRange x.n) x.initial
abbrev initialPart (k : ℕ) := x.loop ((List.finRange x.n).take k) x.initial
abbrev state (k : ℕ) := (x.initialPart k).run f
abbrev turn (i : Fin x.n) := x.step i (x.state f i.val)

theorem append (l r : List (Fin x.n)) (a : A) :
    (x.loop (l ++ r) a).run f = (x.loop r ((x.loop l a).run f)).run f ∧
    (x.loop (l ++ r) a).requests f =
      (x.loop l a).requests f ++ (x.loop r ((x.loop l a).run f)).requests f := by
  induction l generalizing a with
  | nil => simp only [List.nil_append,x.nil,Query.run,Query.requests,and_self]
  | cons i l ih =>
    rw [List.cons_append,x.cons,x.cons,Query.run_bind,Query.run_bind,
      Query.requests_bind,Query.requests_bind,List.append_assoc]
    obtain ⟨run,req⟩ := ih ((x.step i a).run f)
    exact ⟨run,congrArg (List.append _) req⟩

theorem take (i : Fin x.n) :
    (List.finRange x.n).take (i.val+1) = (List.finRange x.n).take i.val ++ [i] := by
  have h : i.val < (List.finRange x.n).length := by simp
  rw [List.take_succ_eq_append_getElem h,List.getElem_finRange]
  rfl

theorem update (i : Fin x.n) :
    x.state f (i.val+1) = (x.turn f i).run f ∧
    (x.initialPart (i.val+1)).requests f = (x.initialPart i.val).requests f ++
      (x.turn f i).requests f := by
  have h := x.append f ((List.finRange x.n).take i.val) [i] x.initial
  simp only [x.cons,Query.run_bind,Query.requests_bind,x.nil,Query.run,Query.requests,
    List.append_nil] at h
  unfold turn state initialPart
  rw [x.take]
  exact h

theorem range (k : ℕ) (hk : k ≤ x.n) :
    (x.initialPart k).requests f =
      ((List.finRange x.n).take k).flatMap (fun i => (x.turn f i).requests f) := by
  induction k with
  | zero => rw [initialPart,List.take_zero,x.nil]; rfl
  | succ k ih =>
    let i : Fin x.n := ⟨k,hk⟩
    rw [(x.update f i).2,x.take i,List.flatMap_append,ih (by omega),
      List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem full : x.initialPart x.n = x.all := by
  unfold initialPart all
  rw [List.take_of_length_le (by simp)]

theorem requests :
    x.all.requests f = (List.finRange x.n).flatMap (fun i => (x.turn f i).requests f) := by
  have h := x.range f x.n le_rfl
  rw [x.full,List.take_of_length_le (by simp)] at h
  exact h

theorem included (i : Fin x.n) (q : Q) (h : q ∈ (x.turn f i).requests f) :
    q ∈ x.all.requests f := by
  rw [x.requests]
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,h⟩

theorem visible (script : Q → Script) :
    (List.finRange x.n).flatMap (fun i => ((x.turn f i).requests f).flatMap script) =
      (x.all.requests f).flatMap script := by
  rw [x.requests,List.flatMap_assoc]

end Series

end GI.Quartic.TableRAM
