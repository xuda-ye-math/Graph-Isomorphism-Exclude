module

public import GIMachine.First.Atom.Number
public import GIReduce.Bound.Height.Detect.Trials

@[expose] public section

/-!
# One trial for alternating recognition on an arbitrary group

A positive factorial screen gives a tentative degree. Only a large
maximal subgroup and a nontrivial stable residual permit descent.
The next trial keeps the faithful point numbering and decreases the
degree bound, irrespective of the existence of an alternating model.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Trial

open Atom GI.Service GI.Tables.Fixed GI.Tables.Fixed.Recognition GI.Height.Compute

structure Node where
  v : View
  [nt : Nontrivial v.G]
  s : List v.G
  hs : listGroup s = ⊤
  k : ℕ

attribute [instance] Node.nt

namespace Node

variable (f : Node)

abbrev t := maximal f.v.D f.s f.hs
abbrev M := Step.M f.v.D f.s f.hs
abbrev R := Step.R f.v.D f.s f.hs
abbrev upper := f.v.restrict f.M
abbrev lower := f.upper.restrict f.R
abbrev gens := fullList f.M f.t rfl
abbrev residual := stable f.v.D f.M f.gens (fullList_eq _ _ _)

def degree := (Detect.degree? (f.v.D.order f.s) f.k).getD 0

def large := limit f.degree < f.v.D.order f.t

def descend := 0 < f.degree ∧ f.large ∧ 1 < f.lower.D.order f.residual.val

def enumerate := 0 < f.degree ∧ ¬ f.large

instance : Decidable f.large :=
  inferInstanceAs (Decidable (limit f.degree < f.v.D.order f.t))

instance : Decidable f.descend :=
  inferInstanceAs (Decidable (0 < f.degree ∧ f.large ∧ 1 < f.lower.D.order f.residual.val))

instance : Decidable f.enumerate :=
  inferInstanceAs (Decidable (0 < f.degree ∧ ¬ f.large))

theorem screened (h : 0 < f.degree) :
    Detect.degree? (f.v.D.order f.s) f.k = some f.degree := by
  unfold degree at h ⊢
  cases he : Detect.degree? (f.v.D.order f.s) f.k with
  | none => rw [he] at h; exact (Nat.lt_irrefl _ h).elim
  | some _ => rfl

theorem positive (h : 0 < f.degree) : 0 < f.k :=
  h.trans_le (Detect.degree_spec (f.screened h)).2.1

theorem residual_nontrivial (h : f.descend) : Nontrivial f.R := by
  have : Finite f.R := Finite.of_injective _ f.lower.D.faithful
  exact Finite.one_lt_card_iff_nontrivial.mp
    (h.2.2.trans_eq (order_eq f.lower.D f.residual.val f.residual.property.1))

variable (h : f.descend)

def first (h : f.descend) : Piece f.R (Fintype.card f.v.X) :=
  letI : Nontrivial f.lower.G := f.residual_nontrivial h
  f.lower.D.piece f.residual.val f.residual.property.1

abbrev middle := f.lower.restrict (f.first h).sub
abbrev middleGens := fullList (f.first h).sub (f.first h).gens (f.first h).generated

def second (h : f.descend) : Piece (f.first h).sub (Fintype.card f.v.X) :=
  letI : Nontrivial (f.middle h).G :=
    (f.first h).sub.nontrivial_iff_ne_bot.mpr (f.first h).ne
  (f.middle h).D.piece (f.middleGens h) (fullList_eq _ _ _)

def child (h : f.descend) : Node where
  v := (f.middle h).restrict (f.second h).sub
  nt := (f.second h).sub.nontrivial_iff_ne_bot.mpr (f.second h).ne
  s := fullList (f.second h).sub (f.second h).gens (f.second h).generated
  hs := fullList_eq _ _ _
  k := f.k - 1

def advance := if h : f.descend then f.child h else f

def word := Codec.nat.put f.k ++ (Codec.permutation f.v.n).list.put (f.s.map f.v.act)

def answer := (Codec.permutation f.v.n).list.put
  ((Detect.trials f.v.D f.s f.hs f.k).data.map f.v.act)

end Node
end GI.RAM.First.Quartic.Inflation.Affine.Height.Trial
