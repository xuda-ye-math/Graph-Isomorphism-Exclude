module

public import GIE.Pieces.Directory

@[expose] public section

/-! # Exact use of each returned list comparison -/

noncomputable section
namespace GIE.Pieces

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

open Cut GIE.Lists GIE.Pasting

structure Query where
  n : ℕ
  b : ℕ
  t : ℕ
  m : ℕ
  bound : 5 ≤ t
  fits : b ≤ t
  A : Cut n
  B : Cut n
  left : Directory A m
  right : Directory B m
  T : Index m b
  law : T.Law
  liveA : left.Ready T
  liveB : right.Ready T
  correct : left.Contains right T
  width : amount A.piece.mark ≤ b
  smallA : ∀ i, amount (A.rim i) ≤ b
  smallB : ∀ i, amount (B.rim i) ≤ b

namespace Query

variable (u : Query) (L : Labels.Port) (z : Candidate.Pool u.n u.t)
  {i j : Fin u.n} {p q : Maps u.n}

def job : Job where
  q := ⟨u.n,3,u.t,u.bound,z,u.A.label,u.B.label⟩
  m := u.m
  b := u.b
  fits := u.fits
  table := u.T
  P i := slots u.b (u.A.rim i)
  Q j := slots u.b (u.B.rim j)
  X := u.left.select
  Y := u.right.select

theorem cell : ((u.job z).build L).accepts p i j ↔
    ∃ r : Maps u.b, u.T.pairs (u.left.select i) (u.right.select j) r ∧
      Align (slots u.b (u.A.rim i)) (slots u.b (u.B.rim j)) p r :=
  (u.job z).accepts L (i := i) (j := j) u.law (u.liveA.all _) (u.liveB.all _)

theorem match_cell (a : u.A.first i) (d : u.B.first j)
    (h : ((u.job z).build L).accepts p i j) : Matching u.A u.B p i j := by
  obtain ⟨r,k,c⟩ := (u.cell L z).mp h
  obtain ⟨e,t⟩ := (Directory.exact u.correct a d).mp k
  refine ⟨e,fun x => ?_⟩
  obtain ⟨f,s,v⟩ := t x
  have w : Shows (u.A.rim x) (u.B.rim (e x)) f r := v
  rw [x.2.2,(e x).2.2] at w
  exact ⟨f,s,fun y l => agree (u.smallB _) w.align c y
    (by rw [← (e x).2.2]; exact l)⟩

theorem covered (h : Transport u.A u.B q) (g : ∀ x, u.B.core x → p x = q x)
    (v : Related u.A u.B p i j) : ((u.job z).build L).accepts p i j := by
  have f : MapsTo (u.A.rim i) (u.B.rim j) q :=
    changeMap v.rim (fun x w => (g _ w.1).symm)
  have d := restriction f (u.smallA i)
  refine (u.cell L z).mpr ⟨_,?_,(adjust d v.rim (fun x w => (g _ w.1).symm)).align⟩
  by_cases w : u.B.first j
  · obtain ⟨e,y⟩ := h.matching f
    refine (Directory.exact u.correct (v.first.mpr w) w).mpr ⟨e,fun x => ⟨q,y x,?_⟩⟩
    change Shows (u.A.rim x) (u.B.rim (e x)) _ _
    rw [x.2.2,(e x).2.2]
    exact d
  · exact Directory.vacuous _ (mt v.first.mp w) w _

end Query

end GIE.Pieces
