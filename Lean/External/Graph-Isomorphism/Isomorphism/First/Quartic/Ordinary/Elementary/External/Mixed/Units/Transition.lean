module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Pivot

@[expose] public section

/-!
# One transition of the complementary idempotent algorithm

After the first failed search no subsequent iteration changes the
pair. Thus a forward loop of the full allotted length exactly
realizes the tail-recursive computation, even on early exit.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.Cut (rem inversePiece firstCut loop finish decideConjugacy)

namespace Stage

variable (s : Stage)

def pack (z : s.B × s.B) := Driver.frame (s.row z.1) ++ s.row z.2

def capacity :=
  let n := s.c.tests.length
  let b := n + 1 + n * s.p
  2*b + 1 + b

theorem small (z : s.B × s.B) : (s.pack z).length ≤ s.capacity := by
  have size (x : s.B) :
      (s.row x).length ≤ s.c.tests.length + 1 + s.c.tests.length * s.p :=
    Coeff.vector_length s.c.tests (fun t => t x)
  rw [pack,List.length_append,Driver.frame_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (size _)) _) (size _)

def move (e f : s.B) (z : s.B × s.B) : s.B × s.B :=
  let i := rem e z.1 z.2
  let j := rem f z.2 z.1
  match firstCut s.c i j with
  | none => z
  | some u => (z.1+u,z.2+inversePiece i j u (Cut.inner s.c u))

theorem advance (e f : s.B) (k : ℕ) (x y : s.B) :
    loop s.c e f (k+1) x y = s.move e f (loop s.c e f k x y) := by
  induction k generalizing x y with
  | zero =>
    rw [loop,loop]
    dsimp only [move]
    cases firstCut s.c (rem e x y) (rem f y x) <;> rfl
  | succ k ih =>
    rw [loop]
    conv_rhs => rw [loop]
    split
    next he => simp only [move,he]
    next => exact ih _ _

end Stage

namespace Ready

variable {α : Type} {Γ : Formula.Context α} {s : α → Stage}
    (h : Ready Γ s)
include h

theorem capacity : Num Γ (fun i => (s i).capacity) := by
  have b := (h.width.add (Num.const _ 1)).add (h.width.mul h.prime)
  exact (((Num.const _ 2).mul b).add (Num.const _ 1)).add b

theorem move (e f : ∀ i, (s i).B) (z : ∀ i, (s i).B × (s i).B)
    (he : Word Γ (fun i => (s i).row (e i))) (hf : Word Γ (fun i => (s i).row (f i)))
    (hz : Word Γ (fun i => (s i).pack (z i))) :
    Word Γ (fun i => (s i).pack ((s i).move (e i) (f i) (z i))) := by
  obtain ⟨hx,hy⟩ := Fields.split hz
  let x := fun i => (z i).1
  let y := fun i => (z i).2
  let a := fun i => rem (e i) (x i) (y i)
  let b := fun i => rem (f i) (y i) (x i)
  let choice := fun i => firstCut (s i).c (a i) (b i)
  have ha := h.rest e x y he hx hy
  have hb := h.rest f y x hf hy hx
  apply Nonunit.by_result choice (h.pivot a b ha hb)
  · intro β g no
    apply (hz.reindex g).congr
    intro i
    unfold Stage.move
    dsimp only
    rw [show firstCut _ _ _ = _ from no i]
    rfl
  · intro β g u hit hu
    have k := h.reindex g
    have inv := k.piece (fun i => a (g i)) (fun i => b (g i)) u (ha.reindex g) (hb.reindex g) hu
    have l := k.add (fun i => x (g i)) u (hx.reindex g) hu
    have r := k.add (fun i => y (g i)) _ (hy.reindex g) inv
    apply ((Fields.frame_word l).append r).congr
    intro i
    unfold Stage.move
    dsimp only
    rw [show firstCut _ _ _ = _ from hit i]
    rfl

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
