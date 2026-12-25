module

public import GIReduce.Bound.Quartic.Driver.Stage
public import GIReduce.Bound.Enumeration.Prices
public import GIReduce.Bound.Enumeration.Accounting
public import GIReduce.Bound.Enumeration.Window.Price

@[expose] public section

/-!
# The faithful dispatcher at the enumeration bound

Keep the physical proposal and continuation types used by the existing
two-pass implementation. The stronger size estimate concerns every
proposal actually reached, including ones which fail the recursion test.
The test and both direct exits use the smaller request threshold.
-/

namespace GI.Enumeration

open GI.Faithful
open GI.Quartic (Proposal Plan Replies Children Child)

variable {d : ℕ}

structure Expansion (p : Parameters) (d : ℕ) where
  expand (x : Faithful.Input d) : 1 < x.degree → requestScale d < x.degree + 2 → Plan p x

variable {p : Parameters}

section

variable (e : ℕ) (x : Faithful.Input d)

def handle (y : Proposal p x) : Query (fun z : Child x => z.val.Reply) y.val.Reply :=
  if h : route (requestScale d) x.degree y.val.degree = .recurse then
    Query.request (Reply := fun z : Child x => z.val.Reply) ⟨y.val, h⟩
  else
    let r := GI.Enumeration.Window.solve e y.val
    .charge r.2 (.done r.1)

theorem induced_good (f : Children x) (hf : ∀ z : Child x, z.val.Good (f z))
    (y : Proposal p x) : y.val.Good (Query.induced (handle e x) f y) := by
  unfold Query.induced handle
  split
  · rename_i h
    exact hf ⟨y.val, h⟩
  · exact GI.Enumeration.Window.solve_correct e y.val

end

namespace Expansion

variable (S : Expansion p d)

def driver (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) :
    Faithful.Driver (layout d) (fun z => z.Reply) where
  step z :=
    if hp : z.degree + 2 ≤ requestScale d then
      let r := GI.Enumeration.Window.solve e z
      .charge r.2 (.done r.1)
    else
      have hs : 1 < z.degree := by have := degree_le_request d; omega
      (S.expand z hs (Nat.lt_of_not_ge hp)).substitute (handle e z)

theorem step_large (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hs : 1 < x.degree) (hp : requestScale d < x.degree + 2) :
    (S.driver e hd).step x = (S.expand x hs hp).substitute (handle e x) := by
  unfold driver
  dsimp only
  rw [dite_eq_right (Nat.not_le_of_gt hp)]

theorem step_small (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hs : x.degree + 2 ≤ requestScale d) :
    (S.driver e hd).step x =
      .charge (GI.Enumeration.Window.solve e x).2 (.done (GI.Enumeration.Window.solve e x).1) := by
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
      f (S.expand z hs hp) (limits p.price d (z.degree + 2)) ∧
      ∀ y ∈ (S.expand z hs hp).requests f,
        Candidate (Scales.mk d) p.domains.candidate.param p.domains.candidate.size z.degree y.val.degree

theorem correct (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (h : S.Correct) (x : Faithful.Input d) :
    x.Good ((S.driver e hd).solve x).answer := by
  induction he : x.degree using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rw [Driver.answer_eq]
    by_cases hp : x.degree + 2 ≤ requestScale d
    · rw [S.step_small e hd x hp]
      exact GI.Enumeration.Window.solve_correct e x
    have hs : 1 < x.degree := by have := degree_le_request d; omega
    rw [S.step_large e hd x hs (Nat.lt_of_not_ge hp), Query.run_substitute]
    apply h
    intro y _
    apply induced_good
    intro z
    exact ih z.val.degree (by rw [← he]; exact (layout d).child_lt z) z.val rfl

end Expansion
end GI.Enumeration
