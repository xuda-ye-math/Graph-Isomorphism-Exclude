module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Rules
public import GIMachine.Quartic.Solvable.Scale.Control
public import GIMachine.Quartic.Solvable.Derivation.Bounds

@[expose] public section

/-!
# Transition count for the transport stack

Twelve transitions per available level and per leaf pay for the
dispatch, both parts of a cut and the final return. A batch spends
two transitions per child and one more on the final merge.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control

open Derivation
open GI.FiniteAlgebra.Dispatch.Cost

def price (h b : ℕ) := b * (12*h+12)

namespace price

variable {a b d h n : ℕ}

theorem mono (h : ℕ) (ha : a ≤ b) : price h a ≤ price h b := Nat.mul_le_mul_right _ ha

theorem next (h : ℕ) (hb : 0 < b) : price h b + 12 ≤ price (h+1) b := by
  unfold price
  rw [Nat.mul_succ 12, Nat.mul_add b (12*h+12)]
  omega

theorem split (h : ℕ) (hb : 0 < b) (ha : a+d ≤ b) :
    price h a + price h d + 8 ≤ price (h+1) b := by
  have he : price h a + price h d = price h (a+d) := (Nat.add_mul _ _ _).symm
  rw [he]
  exact (Nat.add_le_add (mono h ha) (by decide : 8 ≤ 12)).trans (next h hb)

theorem batch (h : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : n*a ≤ b) :
    n*(price h a + 2)+1+3 ≤ price (h+1) b := by
  have ht := (Nat.le_mul_of_pos_right n ha).trans hn
  have he : n * price h a = price h (n*a) := (Nat.mul_assoc _ _ _).symm
  rw [Nat.mul_add,he]
  have hm := mono h hn
  unfold price at *
  rw [Nat.mul_succ 12, Nat.mul_add b (12*h+12)]
  omega

end price

def bound (F : Frame) (c : Capacity F.P) := Scale.base F.p c.b c.g

def room (F : Frame) (c : Capacity F.P) := (bound F c)^50

def compressed (F : Frame) (z : Option (GeneratorCoset F.N.G)) :=
  ∀ b, z = some b → b.generators.length ≤ Nat.card F.P * Nat.card F.P

theorem short_bound (F : Frame) (z : Option (GeneratorCoset F.N.G)) :
    compressed F (short F z) := by
  intro b hb
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp hb
  exact (Sift.fastCompress_correct F.N.π F.N.faithful F.N.points F.N.full w.generators).2

structure Ticket (X : Job) (c : Capacity X.P) (time : ℕ)
    (w : Bits) (z : Option (GeneratorCoset X.N.G)) : Prop where
  small : w.length ≤ (bound X.toFrame c)^20
  short : compressed X.toFrame z
  trace : Trace valid (room X.toFrame c) time w (reply X.act z)

namespace Ticket

variable {X : Job} {c : Capacity X.P} {h n m : ℕ} {w : Bits} {z : Option (GeneratorCoset X.N.G)}

theorem mono (t : Ticket X c n w z) (hm : n ≤ m) : Ticket X c m w z :=
  ⟨t.small,t.short,t.trace.mono hm⟩

theorem enter (fit : Fits c X.N h)
    {i : ℕ} {body child : Bits}
    (accept : valid (prepend i (forward body child (reply X.act z))))
    (size : (tag i body).length ≤ (bound X.toFrame c)^20)
    (hs : compressed X.toFrame z)
    (t : Trace valid (room X.toFrame c) n child (reply X.act z))
    (budget : n+3 ≤ m) :
    Ticket X c m (tag i body) z := by
  have ho := Scale.reply_size (F := X.toFrame) fit z hs
  have hd := Scale.done X.p c.b c.g _ ho
  have leaf : Trace valid (room X.toFrame c) 1 (done (reply X.act z)) (reply X.act z) :=
    .leaf (leave_ok _) hd t.smallOut rfl le_rfl
  have hi : (tag i body).length ≤ room X.toFrame c :=
    GI.Tables.Size.up (Scale.two X.p c.b c.g) size (by decide)
  exact ⟨size,hs,.branch (l := ⟨child,reply X.act z,done (reply X.act z)⟩)
    accept hi t.smallOut rfl t leaf budget⟩

end Ticket
end GI.RAM.First.Quartic.Inflation.Solvable.Control
