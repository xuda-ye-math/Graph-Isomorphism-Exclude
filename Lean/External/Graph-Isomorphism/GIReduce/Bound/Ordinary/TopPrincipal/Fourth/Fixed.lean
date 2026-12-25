module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Move
public import GIReduce.Table.Fixed.Scope

@[expose] public section

/-!
# Short stabilizer replies on the original faithful domain

Every stabilizer inherits the original composition bound. A Schreier
list followed by compression supplies a numbered action. An exact
short answer on this domain lifts without increasing its length.
-/

namespace GI.Vector.Affine.Frame.Coordinate.Chart

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful GI.Tables

variable {p d b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    (C : Chart N) (x : N.VectorPair) (i j : Fin C.count)

def numbered [DecidableEq P] (hg : GammaHat d N.G) :
    Numbered d (Fintype.card P) (C.labels.stabilizer i) :=
  (Fixed.Scope.stabilizer (N.available hg) C.labels i).base

theorem numbered_length [DecidableEq P] (hg : GammaHat d N.G) :
    (C.numbered i hg).gens.length ≤ Fintype.card P ^ 2 :=
  (Fixed.Scope.stabilizer (N.available hg) C.labels i).length

structure Local (C : Chart N) (x : N.VectorPair) (i : Fin C.count) (budget : ℕ) where
  reply : Answer (C.labels.stabilizer i)
  exact : answers reply = C.fixed x i
  short : Compact (Fintype.card P) reply
  work : ℕ
  bound : work ≤ budget

def fromDispatch [DecidableEq P] (hg : GammaHat d N.G)
    (r : Dispatch.Result (C.fixed x i) 0 b) : C.Local x i b where
  reply := shrink (C.numbered i hg) r.answer
  exact := (shrink_exact _ _).trans r.correct
  short := shrink_compact _ _
  work := r.work
  bound := by simpa only [add_zero,zero_add,mul_one] using r.bound

def lift {g : N.G} (h : C.labels.act i g = j) (z : C.Local (back x g) i b) :
    Cell N (C.entries x i j) b where
  reply := {
    data := Dispatch.Result.shift (C.labels.stabilizer i).subtype g z.reply
    short := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hw
      rw [List.length_map,Nat.card_eq_fintype_card,← sq]
      exact z.short u hu }
  exact := by
    rw [Dispatch.Result.shift_exact,z.exact]
    exact C.fixed_image x i j h
  work := z.work
  bound := z.bound

def solve (A : ∀ y k, C.Local y k b) : Cell N (C.entries x i j) b :=
  match h : C.mover i j with
  | none => ⟨N.reject,(C.mover_empty x i j h).symm,0,Nat.zero_le _⟩
  | some g => C.lift x i j (C.mover_hits i j h) (A (back x g) i)

end GI.Vector.Affine.Frame.Coordinate.Chart
