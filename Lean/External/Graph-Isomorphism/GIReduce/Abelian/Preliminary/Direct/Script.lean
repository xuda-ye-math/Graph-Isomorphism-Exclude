module

public import GIReduce.Abelian.Preliminary.Pull

@[expose] public section

/-!
# Adaptive script for a direct preliminary input

The ordinary child is the residual image of the original left side
against the filtered right side. Projecting the surviving right side
finds all pairs matching modulo the centers. Both early exits skip
the corresponding later stages for every service response.
-/

namespace GI.Abelian.Preliminary.Direct

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H P U W : Type} [Group H] [Group P] [Group U] [Group W]

structure Script (S T : GeneratorCoset H) (f : H →* P) (g : H →* U) (z : H →* W) where
  matched : GeneratorCoset P
  first : Lifts f (listGroup T.generators)
  second : ∀ t : GeneratorCoset H, Lifts g (listGroup t.generators)
  left : Lifts z (listGroup S.generators)
  right : Lifts z (listGroup T.generators)

namespace Script

variable {S T : GeneratorCoset H} {f : H →* P} {g : H →* U} {z : H →* W}
    (d : Script S T f g z)

def finish (t : GeneratorCoset H) (answer : Option (GeneratorCoset U)) :=
  partners z S T d.left d.right ((d.second t).pullAnswer t.rep answer)

def next (t : Option (GeneratorCoset H)) :
    Query (@Stage.Reply H P U) (Option (GeneratorCoset H)) :=
  match t with
  | none => .done none
  | some b => .ask (.ordinary (test g (S.project g) b)) (fun a => close (d.finish b a))

def dialogue : Query (@Stage.Reply H P U) (Option (GeneratorCoset H)) :=
  .ask (.matching (test f d.matched T)) fun a =>
    d.next (d.first.pullAnswer T.rep a)

variable (service : ∀ x : Stage H P U, x.Reply)

theorem schedule : Stage.Schedule (d.dialogue.requests service) := by
  let k : Stage H P U := .matching (test f d.matched T)
  let a : Option (GeneratorCoset P) := service k
  change Stage.Schedule (k :: (d.next (d.first.pullAnswer T.rep a)).requests service)
  generalize d.first.pullAnswer T.rep a = t
  cases t with
  | none => exact .stop _
  | some b =>
    let o : Stage H P U := .ordinary (test g (S.project g) b)
    let c : Option (GeneratorCoset U) := service o
    change Stage.Schedule (k :: o :: (close (d.finish b c)).requests service)
    generalize d.finish b c = u
    cases u with
    | none => exact .pair _ _
    | some p => exact .full _ _ p

def Calibrated :=
  (T.solutions ∩ f ⁻¹' d.matched.solutions) ∩ g ⁻¹' (g '' S.solutions) =
    T.solutions ∩ z ⁻¹' (z '' S.solutions)

theorem finish_correct (hc : d.Calibrated) (t : GeneratorCoset H)
    (ht : t.solutions = T.solutions ∩ f ⁻¹' d.matched.solutions)
    (answer : Option (GeneratorCoset U))
    (ha : (test g (S.project g) t).Correct answer) :
    answers (d.finish t answer) = pairedSet z S.solutions T.solutions := by
  apply partners_exact
  rw [pull_right g t (d.second t) _ _ ha,ht,GeneratorCoset.project_correct]
  exact hc

variable {G : Type*} [Group G] (q : H →* G) (Z : Subgroup G)
    (hz : Resolves q z Z) (hc : d.Calibrated)
include hz hc

theorem next_correct (t : Option (GeneratorCoset H))
    (ht : answers t = T.solutions ∩ f ⁻¹' d.matched.solutions)
    (hr : ∀ x ∈ (d.next t).requests service, Stage.Good q Z x (service x)) :
    q '' answers ((d.next t).run service) = q '' S.solutions ∩ q '' T.solutions := by
  cases t with
  | none =>
    have e : pairedSet z S.solutions T.solutions = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hx' : x.2 ∈ T.solutions ∩ z ⁻¹' (z '' S.solutions) :=
        ⟨hx.2.1,x.1,hx.1,hx.2.2⟩
      change (∅ : Set H) = _ at ht
      rw [← show _ = _ from hc,← ht] at hx'
      exact hx'.1
    rw [paired_empty q z Z hz _ _ e]
    exact Set.image_empty _
  | some t =>
    let o : Stage H P U := .ordinary (test g (S.project g) t)
    let a : Option (GeneratorCoset U) := service o
    have ha : (test g (S.project g) t).Correct a := hr o List.mem_cons_self
    exact close_exact q z Z service hz _ _ _ (d.finish_correct hc t ht a ha)
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))

theorem correct (hr : ∀ x ∈ d.dialogue.requests service, Stage.Good q Z x (service x)) :
    q '' answers (d.dialogue.run service) = q '' S.solutions ∩ q '' T.solutions := by
  let a : Option (GeneratorCoset P) := service (.matching (test f d.matched T))
  have ha : (test f d.matched T).Correct a := hr _ List.mem_cons_self
  exact d.next_correct service q Z hz hc _ (pull_right f T d.first _ _ ha)
    (fun x hx => hr x (List.mem_cons_of_mem _ hx))

end Script

end GI.Abelian.Preliminary.Direct
