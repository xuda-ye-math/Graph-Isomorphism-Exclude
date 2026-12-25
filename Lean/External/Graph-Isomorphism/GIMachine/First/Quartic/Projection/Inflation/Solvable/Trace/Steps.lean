module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Trace.Price
public import GIMachine.Quartic.Solvable.Batch.Trace
public import GIMachine.Quartic.Solvable.Join.Trace

@[expose] public section

/-!
# Paying for a transversal of affine subproblems

Each shifted subgroup request uses the same prefix. All replies
come back on the original numbered degree. In particular their
compression bound is independent of the branch being evaluated.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control.Ticket

open Derivation GI.FiniteAlgebra.Dispatch.Cost

variable {X : Job} {c : Capacity X.P} {h a b : ℕ}

theorem batch (fit : Fits c X.N (h+1)) (s : List X.N.G) (hs : s.length ≤ c.g)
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
      (Control.short X.toFrame (GeneratorCoset.merge
        ((Branch.reps X.toFrame s cap).map (Branch.lifted X.toFrame s z)))) := by
  let ws := Branch.reps X.toFrame s cap
  let r := GeneratorCoset.merge (ws.map (Branch.lifted X.toFrame s z))
  have hw : ws.length ≤ cap := (Branch.bound X.toFrame s hi).1
  have hz : ∀ w b, z w = some b → b.generators.length ≤ Nat.card X.P * Nat.card X.P :=
    fun w => (child w).short
  have small : (gather X.toFrame s ws z).length ≤ room X.toFrame c :=
    GI.Tables.Size.up (Scale.two X.p c.b c.g)
      (Scale.reply_size (F := X.toFrame) fit _ (short_bound X.toFrame r)) (by decide)
  have t := Batch.trace (R := valid) (room := room X.toFrame c) (time := price h a)
    X s ws header z (fun i => batch_ok _ (Batch.mem X s ws header z i))
    (Scale.scan (X := X) fit s ws hs (hw.trans hc) header hh z hz) small
    (fun w => (child w).trace)
  exact enter (X := X) (z := Control.short X.toFrame r) fit accept (Scale.main (X := X) fit)
    (short_bound X.toFrame r) t
    (price.batch h ha hb ((Nat.mul_le_mul_right _ hw).trans pay))

open GI.FiniteAlgebra.Dispatch (Result)

theorem divide (fit : Fits c X.N (h+1)) (hb : 0 < b)
    (i : ℕ) (body : Bits) (size : (tag i body).length ≤ (bound X.toFrame c)^20)
    (C : X.N.Cut) (hc : C.rows.length ≤ X.N.width) (j : ℕ) (hj : j ≤ 2) (high : Bits)
    (a d : ℕ) (pay : a+d ≤ b)
    (low : ∀ A : C.lower.Section, ∀ y : GI.FiniteAlgebra.Dispatch.Affine A.frame,
      Result y.solutions 0 a)
    (upper : ∀ A : C.upper.Section, ∀ y : GI.FiniteAlgebra.Dispatch.Affine A.frame,
      Result y.solutions 0 d)
    (accept : valid (prepend i (forward body (split X C j high)
      (result X.toFrame (X.x.split C a d low upper).answer))))
    (th : Ticket (X.quotient C) c (price h d) high (upper .all (X.x.onQuotient C)).answer)
    (tl : ∀ v hv, Fits c (C.lower.restrict v.generators) h →
      Ticket (X.residual C v hv) c (price h a) (tag j (X.residual C v hv).packet)
        (low (.inside v.generators) (X.x.residual C v hv)).answer) :
    Ticket X c (price (h+1) b) (tag i body)
      (Control.short X.toFrame (X.x.split C a d low upper).answer) := by
  let r := (X.x.split C a d low upper).answer
  have sm := Scale.reply_size (F := X.toFrame) fit _ (short_bound X.toFrame r)
  have small (v : GeneratorCoset X.N.G) (hv : v.solutions = (X.x.onQuotient C).solutions)
      (he : (upper .all (X.x.onQuotient C)).answer = some v) :=
    tl v hv (((fit.lower C hc).restrict v.generators (th.short v he)).weaken (Nat.le_succ _))
  have t := Join.trace (R := valid) (room := room X.toFrame c) (i := price h d) (k := price h a)
    X C j high a d low upper split_ok join_ok leave_ok
    (Scale.split (X := X) fit C hc j hj high th.small)
    (Scale.done _ _ _ _ sm)
    (fun v hv he => Scale.join (F := X.toFrame) fit v.rep _ (small v hv he).small)
    th.trace (fun v hv he => (small v hv he).trace)
  refine enter (X := X) fit accept size (short_bound X.toFrame r) t ?_
  rw [Nat.add_comm (price h d)]
  exact price.split h hb pay

theorem terminal (fit : Fits c X.N (h+1)) (hb : 0 < b)
    (s : X.N.action.Scalar)
    (accept : valid (prepend 2 (forward X.packet (scalar X)
      (result X.toFrame (X.x.scalar s).answer)))) :
    Ticket X c (price (h+1) b) (abelian X) (Control.short X.toFrame (X.x.scalar s).answer) := by
  have hs := short_bound X.toFrame (X.x.scalar s).answer
  have sm := Scale.reply_size (F := X.toFrame) fit _ hs
  have hi := Scale.scalar (X := X) fit
  have t : Trace valid (room X.toFrame c) 1 (scalar X) (result X.toFrame (X.x.scalar s).answer) :=
    .leaf (Terminal.ok ⟨X,s⟩) (GI.Tables.Size.up (Scale.two _ _ _) hi (by decide))
      (GI.Tables.Size.up (Scale.two _ _ _) sm (by decide)) rfl le_rfl
  exact enter (X := X) fit accept (Scale.abelian (X := X) fit) hs t
    ((by omega : 1+3 ≤ price h b + 12).trans (price.next h hb))

end GI.RAM.First.Quartic.Inflation.Solvable.Control.Ticket
