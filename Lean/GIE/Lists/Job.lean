module

public import GIE.Lists.Read
public import GIE.Pasting.Play

@[expose] public section

/-! # A trial of the core algorithm and its boundary queries -/

noncomputable section
namespace GIE.Lists

open GI GI.FiniteAlgebra.Transport GI.RAM.First.Quartic.Inflation GIE.Labels GIE.Machine GIE.Closure

variable {m b : ℕ}

open GIE.Pasting

structure Job where
  q : Lift.Stage
  m : ℕ
  b : ℕ
  fits : b ≤ q.t
  table : Index m b
  P : Fin q.n → Frame q.n b
  Q : Fin q.n → Frame q.n b
  X : Fin q.n → Fin m → Prop
  Y : Fin q.n → Fin m → Prop

namespace Job

variable (u : Job) (L : Port)

def task (i j : Fin u.q.n) : Instance :=
  ⟨u.b,u.table.batch (u.X i),u.table.batch (u.Y j)⟩

def allowed (i j : Fin u.q.n) : Candidate.Result u.b := L.answer (u.task i j)

theorem accepted (i j : Fin u.q.n) {g : Maps u.b} :
    g ∈ answers (u.allowed L i j) ↔ Matches (u.table.batch (u.X i)) (u.table.batch (u.Y j)) g := by
  exact Set.ext_iff.mp (L.exact (u.task i j)) g

def build : Constraints u.q.n u.q.t where
  b := u.b
  fits := u.fits
  P := u.P
  Q := u.Q
  allowed := u.allowed L
  law := by
    intro i i' j j' g h k w y z
    exact (u.accepted L i j').mpr (((u.accepted L i j).mp w).trans
      ((u.accepted L i' j).mp y).symm |>.trans ((u.accepted L i' j').mp z))

def trial : Trial := ⟨u.q,u.build L⟩

theorem accepts {i j : Fin u.q.n} {p : Maps u.q.n} (law : u.table.Law)
    (a : ∀ k, u.X i k → u.table.used k) (c : ∀ k, u.Y j k → u.table.used k) :
    (u.build L).accepts p i j ↔ ∃ r, u.table.pairs (u.X i) (u.Y j) r ∧ Align (u.P i) (u.Q j) p r := by
  apply exists_congr
  intro r
  exact and_congr ((u.accepted L i j).trans (law.matches a c)) Iff.rfl

end Job

end GIE.Lists
