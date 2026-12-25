module

public import GIE.Groups.Chain

@[expose] public section

/-! # Uniform output with independent orders -/

noncomputable section
namespace GIE.Groups

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv GIE.Trees GIE.Arrays GIE.Machine

variable {n t : ℕ}
open GIE.Search GI.Recovery

structure Packet where
  r : ℕ
  s : ℕ
  G : Graph r
  H : Graph s
  plan : Settings
  left : (bare G).Pass plan.b plan.t plan.k
  right : (bare H).Pass plan.b plan.t plan.k

namespace Packet

variable (a : Packet)

abbrev b := a.plan.b

def X : Side := ⟨a.r,a.G,a.plan,a.left⟩
def Y : Side := ⟨a.s,a.H,a.plan,a.right⟩

def diag (v : Room) : Packet :=
  ⟨v.n,v.n,v.G,v.H,v.plan,v.left,v.right⟩

abbrev equal (a : Packet) := a.r = a.s
abbrev active (a : Packet) := a.r = a.s ∧ 0 < a.r

def unpack (i : Subtype active) : Room where
  n := i.val.r
  pos := i.property.2
  G := i.val.G
  H := cast (congrArg Search.Graph i.property.1.symm) i.val.H
  plan := i.val.plan
  left := i.val.left
  right := by
    rcases i with ⟨⟨r,s,_,_,_,_,h⟩,e⟩
    have v : r = s := e.1
    subst s
    exact h

theorem unpack_diag (i : Subtype active) : diag (unpack i) = i.val := by
  rcases i with ⟨⟨r,s,G,H,w,h,l⟩,e⟩
  have v : r = s := e.1
  subst s
  rfl

def witness : Option (Fin a.r ≃ Fin a.s) :=
  if h : equal a then
    cast (congrArg (fun j => Option (Fin a.r ≃ Fin j)) h)
      (if p : 0 < a.r then (free (unpack ⟨a,h,p⟩)).output else some (Equiv.refl _))
  else none

theorem live (v : Room) : (diag v).witness = (free v).output := by
  unfold witness
  erw [dite_eq_left (show equal (diag v) from rfl),
    dite_eq_left (show 0 < (diag v).r from v.pos)]
  rfl

theorem valid : GIE.Correct a.G a.H a.witness := by
  by_cases e : equal a
  · by_cases p : 0 < a.r
    · have q : diag (unpack ⟨a,e,p⟩) = a := unpack_diag _
      generalize unpack (⟨a,e,p⟩ : Subtype active) = v at q
      subst a
      rw [live]
      exact (fullCorrect_self ((free v).output,(diag v).X.generators,
        (diag v).Y.generators)).mpr ⟨cross v,(diag v).X.full,(diag v).Y.full⟩ |>.1
    · rcases a with ⟨r,s,G,H,w,x,y⟩
      change r = s at e
      change ¬0 < r at p
      subst s
      obtain rfl := Nat.eq_zero_of_not_pos p
      change ∀ i j : Fin 0, G.Adj i j ↔ H.Adj i j
      exact fun i => Fin.elim0 i
  · rw [witness,dite_eq_right e]
    exact correct_unequal e

def output : GIE.FullReply a.r a.s := (a.witness,a.X.generators,a.Y.generators)

theorem correct : GIE.FullCorrect a.G a.H a.output := ⟨a.valid,a.X.full,a.Y.full⟩

end Packet

end GIE.Groups
