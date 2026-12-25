module

public import GIE.Pasting.Paid

@[expose] public section

/-! # Pulling a rectangle of permitted maps back to the entire group -/

noncomputable section
namespace GIE.Pasting

open GI Equiv GIE.Records GI.FiniteAlgebra.Transport

variable {G H : Type} [Group G] [Group H] {n m b t : ℕ}
open GIE.Actions GIE.Arrays

structure Box where
  n : ℕ
  b : ℕ
  m : ℕ
  t : ℕ
  fits : b ≤ t
  G : Type
  [group : Group G]
  D : Acting G n t
  ρ : G →* Maps m
  P : Fin m → Frame n b
  Q : Fin m → Frame n b
  allowed : Fin m → Fin m → Candidate.Result b
  rectangle : GI.Rectangle (fun i j => answers (allowed i j))

attribute [instance] Box.group

namespace Box

variable (u : Box) {l : ℕ} (S : Backend.Tables l)

def entry (i j : Fin u.m) (z : GeneratorCoset (Maps u.b)) : Entry :=
  ⟨u.n,u.b,u.m,u.t,u.fits,u.G,u.D,u.ρ,i,j,u.P i,u.Q j,z⟩

def row := RightAction.ofPerm u.ρ

def get (i j : Fin u.m) : Option (GeneratorCoset u.G) :=
  (u.allowed i j).bind fun z => (u.entry i j z).reply S

def permits (i j : Fin u.m) (g : u.G) :=
  ∃ r ∈ answers (u.allowed i j), Align (u.P i) (u.Q j) (u.D.embedding g) r

theorem lookup {i j : Fin u.m} {g : u.G} :
    g ∈ answers (u.get S i j) ↔ u.row.act i g = j ∧ u.permits i j g := by
  have eq : u.row.act i g = j ↔ u.ρ g j = i := by
    change (u.ρ g).symm i = j ↔ _
    rw [Equiv.symm_apply_eq,eq_comm]
  rw [get,permits,eq]
  cases u.allowed i j with
  | none =>
    exact ⟨fun h => h.elim,fun ⟨_,_,h,_⟩ => h.elim⟩
  | some z =>
    change g ∈ answers ((u.entry i j z).reply S) ↔ _
    rw [Entry.correct]
    rfl

def matrix : Cells u.G u.m where
  rows := u.row
  get := u.get S
  law := by
    constructor
    · intro i j g hg
      exact ((u.lookup S).mp hg).1
    · intro i i' j j' g h k hg hh hk
      obtain ⟨a,r,hr,ar⟩ := (u.lookup S).mp hg
      obtain ⟨d,s,hs,ds⟩ := (u.lookup S).mp hh
      obtain ⟨e,w,hw,ew⟩ := (u.lookup S).mp hk
      apply (u.lookup S).mpr
      refine ⟨?_,r*s⁻¹*w,u.rectangle hr hs hw,?_⟩
      · rw [RightAction.act_mul,RightAction.act_mul,a,← d,RightAction.act_inv,e]
      · rw [map_mul,map_mul,map_inv]
        exact ar.ternary ds ew

def solutions := {g | ∀ i, u.permits i (u.row.act i g) g}

theorem exact : (u.matrix S).solutions = u.solutions := by
  ext g
  exact forall_congr' fun i => (u.lookup S).trans (and_iff_right rfl)

def solve := ((u.D.table (u.matrix S)).result S).ofEq (u.exact S)

end Box

end GIE.Pasting
