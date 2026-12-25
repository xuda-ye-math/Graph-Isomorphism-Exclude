module

public import GIReduce.Bound.Intersection.Parameters
public import GIReduce.Bound.Quartic.Driver.Accounting
public import GIReduce.Bound.Quartic.Driver.Prices
public import GIReduce.Bound.Quartic.Window.Price

@[expose] public section

/-!
# The quartic driver on compressed faithful inputs

A structural expansion proposes faithful inputs with their squared
degree estimates. The dispatcher tests the new threshold on the parent
and the new recursion guard on every proposal. Both direct exits run
the same window algorithm, with its observed charge.
-/

namespace GI.Quartic

open GI.Faithful

variable {d : ℕ}

abbrev Proposal (p : Parameters) (x : Faithful.Input d) :=
  {y : Faithful.Input d // CandidateBound d p.domains.candidate.param p.domains.candidate.size
    x.degree y.degree}

abbrev Plan (p : Parameters) (x : Faithful.Input d) :=
  Query (fun y : Proposal p x => y.val.Reply) x.Reply

abbrev Replies (p : Parameters) (x : Faithful.Input d) := ∀ y : Proposal p x, y.val.Reply

abbrev Child (x : Faithful.Input d) := (layout d).Child x

abbrev Children (x : Faithful.Input d) := ∀ z : Child x, z.val.Reply

structure Expansion (p : Parameters) (d : ℕ) where
  expand (x : Faithful.Input d) : 1 < x.degree → requestScale d < x.degree + 2 → Plan p x

variable {p : Parameters}

section

variable (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)

def handle (y : Proposal p x) : Query (fun z : Child x => z.val.Reply) y.val.Reply :=
  if h : route (requestScale d) x.degree y.val.degree = .recurse then
    Query.request (Reply := fun z : Child x => z.val.Reply) ⟨y.val, original_edge hd h⟩
  else
    let r := Quartic.Window.solve e y.val
    .charge r.2 (.done r.1)

theorem induced_good (f : Children x) (hf : ∀ z : Child x, z.val.Good (f z))
    (y : Proposal p x) : y.val.Good (Query.induced (handle e hd x) f y) := by
  unfold Query.induced handle
  split
  · rename_i h
    exact hf ⟨y.val, original_edge hd h⟩
  · exact Quartic.Window.solve_correct e y.val

end

namespace Expansion

variable (S : Expansion p d)

def driver (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) :
    Faithful.Driver (layout d) (fun z => z.Reply) where
  step z :=
    if hp : z.degree + 2 ≤ requestScale d then
      let r := Quartic.Window.solve e z
      .charge r.2 (.done r.1)
    else
      have hs : 1 < z.degree := by have := degree_le_request hd; omega
      (S.expand z hs (Nat.lt_of_not_ge hp)).substitute (handle e hd z)

theorem step_large (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hs : 1 < x.degree) (hp : requestScale d < x.degree + 2) :
    (S.driver e hd).step x = (S.expand x hs hp).substitute (handle e hd x) := by
  unfold driver
  dsimp only
  rw [dite_eq_right (Nat.not_le_of_gt hp)]

theorem step_small (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hs : x.degree + 2 ≤ requestScale d) :
    (S.driver e hd).step x =
      .charge (Quartic.Window.solve e x).2 (.done (Quartic.Window.solve e x).1) := by
  unfold driver
  dsimp only
  rw [dite_eq_left hs]

def Correct : Prop :=
  ∀ (z : Faithful.Input d) (hs : 1 < z.degree) (hp : requestScale d < z.degree + 2)
    (f : Replies p z), (∀ y ∈ (S.expand z hs hp).requests f, y.val.Good (f y)) →
      z.Good ((S.expand z hs hp).run f)

def Priced : Prop :=
  ∀ (z : Faithful.Input d) (hs : 1 < z.degree) (hp : requestScale d < z.degree + 2)
    (f : Replies p z), Query.Within (fun y : Proposal p z => y.val.measure)
      f (S.expand z hs hp) (limits p.price d (z.degree + 2))

theorem correct (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (h : S.Correct) (x : Faithful.Input d) :
    x.Good ((S.driver e hd).solve x).answer := by
  induction he : x.degree using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rw [Driver.answer_eq]
    by_cases hp : x.degree + 2 ≤ requestScale d
    · rw [S.step_small e hd x hp]
      exact Quartic.Window.solve_correct e x
    have hs : 1 < x.degree := by have := degree_le_request hd; omega
    rw [S.step_large e hd x hs (Nat.lt_of_not_ge hp), Query.run_substitute]
    apply h
    intro y _
    apply induced_good
    intro z
    exact ih z.val.degree (by rw [← he]; exact (layout d).child_lt z) z.val rfl

end Expansion
end GI.Quartic
