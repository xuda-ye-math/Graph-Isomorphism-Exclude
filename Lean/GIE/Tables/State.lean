module

public import GIE.Trees.Find

@[expose] public section

/-! # Exact boundary images for the full matrix of ordered pairs at one depth -/

noncomputable section
namespace GIE.Tables

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv GIE.Trees GIE.Lists

variable {u : Round} {d : ℕ}

def size (u : Round) := 2*u.n
abbrev Key (u : Round) := Fin (size u)

def slot (u : Round) (d : ℕ) (i : Key u) :=
  (u.ink i.divNat).piece u.b (degree u.b) d i.modNat

def address (i : Key u) (x : Fin u.n) : Key u := finProdFinEquiv (i.divNat,x)

def folder (u : Round) (d : ℕ) (i : Key u) :
    (core (slot u d i) u.b (degree u.b)).Directory (size u) :=
  ⟨address i,fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩

theorem child {i : Key u} {x : Fin u.n}
    (h : (core (slot u d i) u.b (degree u.b)).first x) :
    slot u (d+1) (address i x) = (core (slot u d i) u.b (degree u.b)).child x := by
  have p : ((address i x).divNat,(address i x).modNat) = (i.divNat,x) :=
    finProdFinEquiv.symm_apply_apply _
  rw [slot,(Prod.mk.inj p).1,(Prod.mk.inj p).2]
  exact Ink.at_child (G := u.ink i.divNat) (d := d) (i := i.modNat) h

structure Solved (u : Round) (d : ℕ) where
  data : Key u → Key u → Candidate.Result u.b
  exact : ∀ i j, answers (data i j) = (slot u d i).maps (slot u d j) u.b
  short : ∀ i j, Short (data i j)

namespace Solved

variable (a : Solved u d)

def index : Index (size u) u.b := ⟨fun _ => True,a.data⟩

theorem arrows (i j : Key u) :
    a.index.arrows i j = (slot u d i).maps (slot u d j) u.b := a.exact i j

theorem law : a.index.Law := by
  constructor
  · intro i _
    rw [a.arrows]
    exact Piece.maps_one _
  · intro i j _ _ w h
    rw [a.arrows] at h ⊢
    exact Piece.maps_inv h
  · intro i j k _ _ _ r s v z
    rw [a.arrows] at v z ⊢
    exact Piece.maps_mul v z

theorem lower (a : Solved u (d+1)) (i j : Key u) :
    (folder u d i).Contains (folder u d j) a.index := by
  intro x y p q
  change a.index.arrows (address i x) (address j y) = _
  rw [a.arrows,child p,child q]

end Solved

end GIE.Tables
