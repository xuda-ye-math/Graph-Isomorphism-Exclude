module

public import GIReduce.Bound.Height.Paired.Service
public import GIReduce.Table.Fixed.Prefix.Matching

@[expose] public section

/-!
# Standalone paired table reduction

The raised comparison supports three matching widths. Retain its
degree, packet and index allowances and install the comparison's work
and call monomials. The verified table procedure then leaves only
ordinary short intersections in the root frame.
-/

namespace GI.Faithful.Linked.Paired

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {G Q : Type} [Group G] [Group Q] {d m s k n a e : ℕ}
    (x : Paired d m s k n G Q) {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

def tariff (a : ℕ) (p : Monomial) (e : ℕ) (r : Tables.Rates) : Rules :=
  let c := Raised.rates a p e r
  { c with prices :=
    ⟨Raised.comparisonWork a p r,Raised.comparisonCalls a p r,c.prices.bits⟩ }

theorem supplied (a : ℕ) (p : Monomial) (e : ℕ) (r : Tables.Rates) (j : Internal d) :
    Raised.Budget a p e r (tariff a p e r) j :=
  (Raised.budget a p e r j).widen ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

structure Comparison (R : Frame j) (c : Rules) (left right : Perm n) where
  body : R.ShortProgram c (Answer G)
  reject : ∀ f, x.test = false → body.run f = none ∧ body.requests f = []
  valid : ∀ f, x.test = true → (∀ y ∈ body.requests f, y.val.Good (f y)) →
    values (body.run f) = x.B.equalizer left right
  short : ∀ f, Tables.Compact m (body.run f)
  price : ∀ f, Query.Within (fun y => y.val.measure) f body
    (c.prices.limits (Scales.mk d) j.measure)

variable (hd : 5 ≤ d) (scope : R.Raised F p e) (data : x.Displayed F a)
    (left right : Perm n)

def comparisonWith (ord : ExceptionalOrder.{0} d a) (T : Tables.Reduction r d)
    (ht : T.Correct) (hp : T.Priced) : x.Comparison R (tariff a p e r) left right where
  body := x.checked ord scope (supplied a p e r j) data T left right
  reject f h :=
    let z := x.checked_reject ord scope (supplied a p e r j) data T left right f h
    ⟨z.1,z.2.1⟩
  valid f h := x.checked_exact ord scope (supplied a p e r j) data T left right f h ht hp
  short f := x.checked_short ord scope (supplied a p e r j) data T left right f
  price f :=
    let z := x.checked_priced ord scope (supplied a p e r j) data T left right f hd hp
    ⟨z.1,z.2,fun y _ => y.property.bits⟩

noncomputable def comparison (h : ExceptionalAut.{0} d a) (r : Tables.Rates) :
    x.Comparison R (tariff a p e (Matching.rates r a)) left right :=
  x.comparisonWith hd scope data left right h.order (Matching.tables r hd h)
    (Matching.tables_correct r hd h) (Matching.tables_priced r hd h)

end GI.Faithful.Linked.Paired
