module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Space

@[expose] public section

/-!
# Stack traces for forwarding, branching and terminal calls

Use the affine stack's transition allowance. The subgroup batch
calls the restricted subspace job with the same header for every
transversal element. All eventual answers are compressed on return.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation
open GI.FiniteAlgebra.Dispatch.Cost
open Solvable.Control (forward price bound room short_bound compressed)

structure Ticket (X : Job) (c : Capacity X.P) (time : ℕ)
    (w : Bits) (z : Option (GeneratorCoset X.N.G)) : Prop where
  small : w.length ≤ (bound X.toFrame c)^20
  short : compressed X.toFrame z
  trace : Trace valid (room X.toFrame c) time w (reply X.act z)

namespace Ticket

variable {X : Job} {c : Capacity X.P} {h n m : ℕ} {w : Bits} {z : Option (GeneratorCoset X.N.G)}

theorem mono (t : Ticket X c n w z) (hm : n ≤ m) : Ticket X c m w z :=
  ⟨t.small,t.short,t.trace.mono hm⟩

theorem enter (fit : Reserve X c h)
    {i : ℕ} {body child : Bits}
    (accept : valid (prepend i (forward body child (reply X.act z))))
    (size : (tag i body).length ≤ (bound X.toFrame c)^20)
    (hs : compressed X.toFrame z)
    (t : Trace valid (room X.toFrame c) n child (reply X.act z))
    (budget : n+3 ≤ m) :
    Ticket X c m (tag i body) z := by
  have ho := Scale.reply_size (F := X.toFrame) fit.fit z hs
  have hd := Scale.done X.p c.b c.g _ ho
  have leaf : Trace valid (room X.toFrame c) 1 (done (reply X.act z)) (reply X.act z) :=
    .leaf (leave_ok _) hd t.smallOut rfl le_rfl
  have hi : (tag i body).length ≤ room X.toFrame c :=
    GI.Tables.Size.up (Scale.two X.p c.b c.g) size (by decide)
  exact ⟨size,hs,.branch (l := ⟨child,reply X.act z,done (reply X.act z)⟩)
    accept hi t.smallOut rfl t leaf budget⟩


variable {a b : ℕ}

theorem batch (fit : Reserve X c (h+1)) (s : List X.N.G) (hs : s.length ≤ c.g)
    (cap : ℕ) (hi : (listGroup s).index ≤ cap)
    (hc : cap ≤ (bound X.toFrame c)^29)
    (header : Bits) (hh : header.length ≤ (bound X.toFrame c)^16)
    (z : X.N.G → Option (GeneratorCoset (listGroup s)))
    (ha : 0 < a) (hb : 0 < b) (pay : cap*a ≤ b)
    (accept : valid (prepend 1 (forward X.packet (beginBatch X s cap header)
      (gather X.toFrame s (Branch.reps X.toFrame s cap) z))))
    (child : ∀ w, Ticket (X.restrict s w) c (price h a)
      (header ++ (X.restrict s w).packet) (z w)) :
    Ticket X c (price (h+1) b) (main X)
      (Solvable.Control.short X.toFrame (GeneratorCoset.merge
        ((Branch.reps X.toFrame s cap).map (Branch.lifted X.toFrame s z)))) := by
  let ws := Branch.reps X.toFrame s cap
  let r := GeneratorCoset.merge (ws.map (Branch.lifted X.toFrame s z))
  have hw : ws.length ≤ cap := (Branch.bound X.toFrame s hi).1
  have hz : ∀ w b, z w = some b → b.generators.length ≤ Nat.card X.P * Nat.card X.P :=
    fun w => (child w).short
  have small : (gather X.toFrame s ws z).length ≤ room X.toFrame c :=
    GI.Tables.Size.up (Scale.two X.p c.b c.g)
      (Scale.reply_size (F := X.toFrame) fit.fit _ (short_bound X.toFrame r)) (by decide)
  have t := Batch.trace (R := valid) (room := room X.toFrame c) (time := price h a)
    X s ws header z (fun i => batch_ok _ (Batch.mem X s ws header z i))
    (SizeBound.scan (X := X) fit s ws hs (hw.trans hc) header hh z hz) small
    (fun w => (child w).trace)
  exact enter (X := X) (z := Solvable.Control.short X.toFrame r) fit accept (SizeBound.main (X := X) fit)
    (short_bound X.toFrame r) t
    (Solvable.Control.price.batch h ha hb ((Nat.mul_le_mul_right _ hw).trans pay))

theorem terminal (fit : Reserve X c (h+1)) (hb : 0 < b)
    (s : X.N.action.Scalar)
    (accept : valid (prepend 2 (forward X.packet (scalar X)
      (result X.toFrame (X.scalar s))))) :
    Ticket X c (price (h+1) b) (abelian X) (Solvable.Control.short X.toFrame (X.scalar s)) := by
  have hs := short_bound X.toFrame (X.scalar s)
  have sm := Scale.reply_size (F := X.toFrame) fit.fit _ hs
  have hi := SizeBound.scalar (X := X) fit
  have t : Trace valid (room X.toFrame c) 1 (scalar X) (result X.toFrame (X.scalar s)) :=
    .leaf (Terminal.ok ⟨X,s⟩) (GI.Tables.Size.up (Scale.two _ _ _) hi (by decide))
      (GI.Tables.Size.up (Scale.two _ _ _) sm (by decide)) rfl le_rfl
  exact enter (X := X) fit accept (SizeBound.abelian (X := X) fit) hs t
    ((by omega : 1+3 ≤ price h b + 12).trans (Solvable.Control.price.next h hb))

end Ticket

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow
