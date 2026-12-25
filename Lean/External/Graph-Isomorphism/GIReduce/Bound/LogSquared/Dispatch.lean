module

public import GITheory.Bound.LogSquared.TwoPass
public import GIReduce.Bound.Enumeration.Exact.Passes

@[expose] public section

/-!
# The faithful dispatcher at the squared-log price

The parent exits exactly at degree at most d. The generic driver only
needs a well-founded edge type, so its fixed internal threshold is two.
The actual d guard appears in the step, before a structural pass starts.
-/

namespace GI.LogSquared
open GI.Faithful
open GI.Quartic (Proposal Plan Replies)

structure Direct (t : ℕ) where
  fee : ℕ
  answer : ∀ {d}, (x : Faithful.Input d) → x.Reply
  good : ∀ {d} (x : Faithful.Input d), x.Good (answer x)

def cutoff (p : DomainBounds) :=
  2 * fallbackPower (exponent p).param (exponent p).size + 1

def frame (d : ℕ) : Layout (Faithful.Input d) := ⟨⟨0⟩,fun x => x.degree⟩

variable {d : ℕ} {p : Parameters}

abbrev Child (x : Faithful.Input d) := (frame d).Child x
abbrev Children (x : Faithful.Input d) := ∀ z : Child x, z.val.Reply

theorem edge {s v : ℕ} (hs : 1 < s) (hv : v^4 ≤ s^3) :
    route (Scales.mk 0).P s v = .recurse :=
  recurse_iff.mpr ⟨hs,show 2 < s+2 by omega,hv⟩

structure Expansion (p : Parameters) (d : ℕ) where
  expand (x : Faithful.Input d) : 1 < x.degree → d < x.degree → Plan p x

variable (D : Direct (cutoff p.domains)) (x : Faithful.Input d)

def handle (hs : 1 < x.degree) (y : Proposal p x) :
    Query (fun z : Child x => z.val.Reply) y.val.Reply :=
  if h : y.val.degree^4 ≤ x.degree^3 then
    Query.request (Reply := fun z : Child x => z.val.Reply) ⟨y.val,edge hs h⟩
  else .charge (scale d ^ D.fee) (.done (D.answer y.val))

theorem induced_good (hs : 1 < x.degree) (f : Children x)
    (hf : ∀ z : Child x, z.val.Good (f z)) (y : Proposal p x) :
    y.val.Good (Query.induced (handle D x hs) f y) := by
  unfold Query.induced handle
  split
  · exact hf _
  · exact D.good _

namespace Expansion

variable (S : Expansion p d) (hd : 1 < d)

def driver (S : Expansion p d) (D : Direct (cutoff p.domains)) (hd : 1 < d) :
    Faithful.Driver (frame d) (fun z => z.Reply) where
  step z :=
    if h : z.degree ≤ d then
      .charge (scale d ^ D.fee) (.done (D.answer z))
    else
      have hl := Nat.lt_of_not_ge h
      (S.expand z (hd.trans hl) hl).substitute (handle D z (hd.trans hl))

theorem small (h : x.degree ≤ d) :
    (S.driver D hd).step x = .charge (scale d ^ D.fee) (.done (D.answer x)) := by
  simp only [driver,dite_eq_left h]

theorem large (h : d < x.degree) :
    (S.driver D hd).step x =
      (S.expand x (hd.trans h) h).substitute (handle D x (hd.trans h)) := by
  simp only [driver,dite_eq_right h.not_ge]

def Correct : Prop :=
  ∀ z hs hl (f : Replies p z), (∀ y ∈ (S.expand z hs hl).requests f, y.val.Good (f y)) →
    z.Good ((S.expand z hs hl).run f)

theorem correct (h : S.Correct) : x.Good ((S.driver D hd).solve x).answer := by
  induction he : x.degree using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rw [Driver.answer_eq]
    rcases le_or_gt x.degree d with hearly|hl
    · rw [S.small D x hd hearly]
      exact D.good _
    rw [S.large D x hd hl,Query.run_substitute]
    apply h
    intro y _
    apply induced_good
    intro z
    exact ih z.val.degree (by rw [← he]; exact (frame d).child_lt z) z.val rfl

end Expansion
end GI.LogSquared
