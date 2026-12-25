module

public import GIReduce.Abelian.Preliminary.Cover.Pairs
public import GIReduce.Abelian.Preliminary.Controller.Spec
public import GIReduce.Abelian.Preliminary.Centers

@[expose] public section

/-!
# Direct intersection on one permutation cover

The only group in the executable script is the original chart H.
All three projected tests are represented by lists of denominator
generators. In particular, no small faithful permutation action of
a quotient is assumed.
-/

namespace GI.Abelian.Preliminary.Cover

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H : Type} [Group H] {n : ℕ}

structure Linked (H : Type) [Group H] (n : ℕ) where
  u : H →* Perm n
  faithful : Function.Injective u
  matched : GeneratorCoset H
  action : List H
  residual : List H
  centers : List H

namespace Linked

variable (d : Linked H n) (S T : GeneratorCoset H)

def finish (t : GeneratorCoset H) (a : Option (GeneratorCoset H)) :=
  align d.centers S d.u d.faithful (filter d.residual t d.u d.faithful a)

def next (t : Option (GeneratorCoset H)) :
    Query (@Stage.Reply H H H) (Option (GeneratorCoset H)) :=
  match t with
  | none => .done none
  | some b => .ask (.ordinary (question d.residual S b))
      (fun a => close (d.finish S b a))

def dialogue : Query (@Stage.Reply H H H) (Option (GeneratorCoset H)) :=
  .ask (.matching (question d.action d.matched T))
    (fun a => d.next S (filter d.action T d.u d.faithful a))

variable (service : ∀ x : Stage H H H, x.Reply)

theorem schedule : Stage.Schedule ((d.dialogue S T).requests service) ∧
    (d.dialogue S T).localCost service = 0 := by
  let k : Stage H H H := .matching (question d.action d.matched T)
  let a : Option (GeneratorCoset H) := service k
  change Stage.Schedule (k :: (d.next S (filter d.action T d.u d.faithful a)).requests service) ∧
    (d.next S (filter d.action T d.u d.faithful a)).localCost service = 0
  generalize filter d.action T d.u d.faithful a = t
  cases t with
  | none => exact ⟨.stop _,rfl⟩
  | some b =>
    let o : Stage H H H := .ordinary (question d.residual S b)
    let c : Option (GeneratorCoset H) := service o
    change Stage.Schedule (k :: o :: (close (d.finish S b c)).requests service) ∧
      (close (d.finish S b c)).localCost service = 0
    generalize d.finish S b c = p
    cases p with
    | none => exact ⟨.pair _ _,rfl⟩
    | some p => exact ⟨.full _ _ p,rfl⟩

variable {P U W : Type*} [Group P] [Group U] [Group W]
    (f : H →* P) (g : H →* U) (z : H →* W)

structure Valid : Prop where
  action : listGroup d.action = f.ker
  residual : listGroup d.residual = g.ker
  centers : listGroup d.centers = z.ker
  exact : (T.solutions ∩ f ⁻¹' (f '' d.matched.solutions)) ∩ g ⁻¹' (g '' S.solutions) =
    T.solutions ∩ z ⁻¹' (z '' S.solutions)

variable (v : d.Valid S T f g z)
include v

theorem finish_exact (t : GeneratorCoset H)
    (ht : t.solutions = T.solutions ∩ f ⁻¹' (f '' d.matched.solutions))
    (a : Option (GeneratorCoset H)) (ha : (question d.residual S t).Correct a) :
    answers (d.finish S t a) = pairedSet z S.solutions T.solutions := by
  apply full_pairs z _ _ _ _ _ v.centers
  rw [filter_exact g _ _ _ _ _ v.residual _ ha,ht]
  exact v.exact

variable {G : Type*} [Group G] (q : H →* G) (Z : Subgroup G) (hz : Resolves q z Z)
include hz

theorem next_exact (t : Option (GeneratorCoset H))
    (ht : answers t = T.solutions ∩ f ⁻¹' (f '' d.matched.solutions))
    (hr : ∀ x ∈ (d.next S t).requests service, Stage.Good q Z x (service x)) :
    q '' answers ((d.next S t).run service) = q '' S.solutions ∩ q '' T.solutions := by
  cases t with
  | none =>
    have empty : pairedSet z S.solutions T.solutions = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hx' : x.2 ∈ T.solutions ∩ z ⁻¹' (z '' S.solutions) :=
        ⟨hx.2.1,x.1,hx.1,hx.2.2⟩
      change (∅ : Set H) = _ at ht
      rw [← v.exact,← ht] at hx'
      exact hx'.1
    rw [paired_empty q z Z hz _ _ empty]
    exact Set.image_empty _
  | some t =>
    let o : Stage H H H := .ordinary (question d.residual S t)
    let a : Option (GeneratorCoset H) := service o
    have ha : (question d.residual S t).Correct a := hr o List.mem_cons_self
    exact close_exact q z Z service hz _ _ _ (d.finish_exact S T f g z v t ht a ha)
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))

theorem correct (hr : ∀ x ∈ (d.dialogue S T).requests service, Stage.Good q Z x (service x)) :
    q '' answers ((d.dialogue S T).run service) = q '' S.solutions ∩ q '' T.solutions := by
  let a : Option (GeneratorCoset H) := service (.matching (question d.action d.matched T))
  have ha : (question d.action d.matched T).Correct a := hr _ List.mem_cons_self
  exact d.next_exact S T service f g z v q Z hz _
    (filter_exact f _ _ _ _ _ v.action _ ha) (fun x hx => hr x (List.mem_cons_of_mem _ hx))

end Linked

end GI.Abelian.Preliminary.Cover
