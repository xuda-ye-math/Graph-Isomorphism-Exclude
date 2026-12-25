module

public import GIReduce.Table.Fixed.Merge.Job

@[expose] public section

/-!
# Choosing a local nonabelian merge

Short child orbits take one wreath question. Longer ones with an image
of order below the cap use lifted permutations. Only the remaining
cases reach the large-image operation. An unrestricted exact version of
that operation is available by listing, with no polynomial cost claim.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.Bound

variable {G H : Type} [Group G] [Group H] {s d k : ℕ} {r : Rates}
    {R : Numbered d s G}

namespace Job

variable (x : Job s H) (S : Scope R H) (t : Tables.Input G) (hd : 1 ≤ d)

structure Wide (k : ℕ) : Prop where
  long : d < x.degree
  order : limit R t k < Nat.card x.action.toPerm.range

def listing (r : Rates) : Cmd R r t (Answer H) :=
  .charge (x.scanUnits S * t.measure R ^ r.operation)
    (S.listed r t hd x.p x.a x.c x.u (x.reps S))

theorem listing_exact (f : Replies R r t) (hc : Compatible x.source (entries x.c))
    (h : Valid f (x.listing S t hd r)) :
    Exact ((x.listing S t hd r).run f) x.solutions := by
  rw [Valid, listing, Query.requests] at h
  rw [listing, Query.run, solutions]
  exact S.listed_exact r t hd x.p x.a x.c x.u (x.reps S) f hc (x.covers S) h

theorem listing_within (f : Replies R r t) (hc : SmallCells s x.c) :
    let b := Scope.listedLimits (R := R) r t s x.n (x.order S)
    Query.Within (fun q => q.val.measure R) f (x.listing S t hd r)
      ⟨x.scanUnits S * t.measure R ^ r.operation + b.work, b.calls, b.bits⟩ := by
  have he := S.listed_within r t hd x.p x.a x.c x.u (x.reps S) f hc
  rw [x.count] at he
  exact Charges.charge _ he

end Job

structure Large (r : Rates) (d k : ℕ) where
  call {G H : Type} [Group G] [Group H] {s : ℕ}
    {R : Numbered d s G} (S : Scope R H) (t : Tables.Input G) (x : Job s H)
    (hw : x.Wide (R := R) t k) : Cmd R r t (Answer H)

namespace Large

variable (M : Large r d k)

def Correct :=
  ∀ {G H : Type} [Group G] [Group H] {s : ℕ}
    {R : Numbered d s G} (S : Scope R H) (t : Tables.Input G) (x : Job s H)
    (hw : x.Wide (R := R) t k) (f : Replies R r t),
    Compatible x.source (entries x.c) → Valid f (M.call S t x hw) →
      Exact ((M.call S t x hw).run f) x.solutions

def Priced :=
  ∀ {G H : Type} [Group G] [Group H] {s : ℕ}
    {R : Numbered d s G} (S : Scope R H) (t : Tables.Input G) (x : Job s H)
    (hw : x.Wide (R := R) t k) (f : Replies R r t),
    x.n ≤ t.measure R ^ 4 → Factor.ShortPower x.B x.U (t.measure R) → SmallCells s x.c →
      Query.Within (fun q => q.val.measure R) f (M.call S t x hw)
        (r.limits (Scales.mk d) (t.measure R))

variable (hd : 1 ≤ d)

def exhaustive (r : Rates) (k : ℕ) : Large r d k where
  call S t x _ := x.listing S t hd r

theorem exhaustive_correct (r : Rates) (k : ℕ) : (exhaustive hd r k).Correct :=
  fun S t x _ f hc h => x.listing_exact S t hd f hc h

theorem exceeds (S : Scope R H) (t : Tables.Input G) (x : Job s H)
    (hw : x.Wide (R := R) t k) : limit R t k < (x.reps S).length := by
  rw [x.count, x.order_exact]
  exact hw.order

variable (S : Scope R H) (t : Tables.Input G) (x : Job s H)

def dispatch : Cmd R r t (Answer H) :=
  if hl : x.degree ≤ d then S.short r t x.p x.a x.c x.u hl
  else
    .charge (x.setupUnits S * t.measure R ^ r.operation)
      (if ho : x.order S ≤ limit R t k then x.listing S t hd r
       else M.call S t x ⟨Nat.lt_of_not_ge hl,
         (Nat.lt_of_not_ge ho).trans_eq (x.order_exact S)⟩)

theorem dispatch_exact (hm : M.Correct) (f : Replies R r t)
    (hc : Compatible x.source (entries x.c)) (h : Valid f (M.dispatch hd S t x)) :
    Exact ((M.dispatch hd S t x).run f) x.solutions := by
  revert h
  unfold dispatch
  split
  · exact S.short_exact r t x.p x.a x.c x.u _ f hc.ternary
  intro h
  rw [Valid, Query.requests] at h
  rw [Query.run]
  revert h
  split
  · exact x.listing_exact S t hd f hc
  · exact hm S t x _ f hc

end Large

end GI.Tables.Fixed
