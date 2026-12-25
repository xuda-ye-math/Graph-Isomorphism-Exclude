module

public import GIMachine.First.Affine.Chart.Locate.Support

@[expose] public section

/-!
# One descent along nested alternating sections

The state carries a generating list and a bound on the natural degree.
A large maximal subgroup yields two successive normal pieces in the
perfect residual. Their final section still acts on the original
numbered points. The small branch leaves the state fixed.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate

open Atom GI.Service GI.Tables.Fixed.Recognition

structure Frame where
  v : View
  s : List v.G
  hs : listGroup s = ⊤
  d : ℕ
  hm : Model v.G d

namespace Frame

variable (f : Frame)

instance : Nontrivial f.v.G := f.hm.nontrivial

theorem positive : 0 < f.d := by
  obtain ⟨_,_,_,h,h',_⟩ := f.hm
  omega

theorem raised : Model f.v.G (f.d - 1 + 1) := by
  rw [Nat.sub_add_cancel f.positive]
  exact f.hm

abbrev t := maximal f.v.D f.s f.hs
abbrev M := Step.M f.v.D f.s f.hs
abbrev R := Step.R f.v.D f.s f.hs
abbrev upper := f.v.restrict f.M
abbrev lower := f.upper.restrict f.R
abbrev gens := fullList f.M f.t rfl
abbrev base := stable f.v.D f.M f.gens (fullList_eq _ _ _)

def Big := limit (degree f.v.D f.s f.hs f.hm).val < f.v.D.order f.t

instance : Decidable f.Big :=
  inferInstanceAs (Decidable (limit (degree f.v.D f.s f.hs f.hm).val < f.v.D.order f.t))

theorem raised_big (h : f.Big) :
    limit (degree f.v.D f.s f.hs f.raised).val < f.v.D.order f.t := by
  have e : ∀ (k : ℕ) (hk : Model f.v.G k), k = f.d →
      (degree f.v.D f.s f.hs hk).val = (degree f.v.D f.s f.hs f.hm).val := by
    intro k _ hk
    subst k
    rfl
  rw [e _ f.raised (Nat.sub_add_cancel f.positive)]
  exact h

variable (h : f.Big)

theorem nontrivial (h : f.Big) : Nontrivial f.R :=
  Step.nontrivial f.v.D f.s f.hs f.raised (f.raised_big h)

def first (h : f.Big) : Piece f.R (Fintype.card f.v.X) :=
  letI : Nontrivial f.lower.G := f.nontrivial h
  f.lower.D.piece f.base.val f.base.property.1

abbrev middle := f.lower.restrict (f.first h).sub
abbrev middleGens := fullList (f.first h).sub (f.first h).gens (f.first h).generated

def second (h : f.Big) : Piece (f.first h).sub (Fintype.card f.v.X) :=
  letI : Nontrivial (f.middle h).G :=
    (f.first h).sub.nontrivial_iff_ne_bot.mpr (f.first h).ne
  (f.middle h).D.piece (f.middleGens h) (fullList_eq _ _ _)

def child (h : f.Big) : Frame where
  v := (f.middle h).restrict (f.second h).sub
  s := fullList (f.second h).sub (f.second h).gens (f.second h).generated
  hs := fullList_eq _ _ _
  d := f.d - 1
  hm := Step.child f.v.D f.s f.hs f.raised (f.raised_big h) (f.first h) (f.second h)

def advance := if hl : f.Big then f.child hl else f

def word := Codec.nat.put f.d ++ (Codec.permutation f.v.n).list.put (f.s.map f.v.act)

def answer := (Codec.permutation f.v.n).list.put
  ((candidates f.v.D f.s f.hs f.d f.hm).data.map f.v.act)

end Frame
end GI.RAM.First.Affine.Chart.Locate
