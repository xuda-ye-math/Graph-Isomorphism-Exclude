module

public import GIMachine.Window.ProjectBody
public import GIMachine.Window.Diagonal
public import GIMachine.Window.Option

@[expose] public section

/-!
# Projecting a full optional reply

Every row is contracted by direct table operations. The output length
bound here is on the uncompressed generator list. The program accepts a
separate unary degree because an empty answer carries no table header.
-/

namespace GI.RAM.Window.Projection

open GI.Faithful

def workspace (s : State) :=
  clean s ∧ s.reg 1 = [] ∧ s.reg 8 = [] ∧ s.reg 9 = [] ∧ s.reg 10 = []

def someAnswer := Program.seq dropBit (.seq body (.op (.push 1 true)))

def program := Program.branch (.top 0) someAnswer absent

def bound (n B m : ℕ) := 200*(n+1)^3*(B+1)*(m+1)

theorem body_le (n B m M : ℕ) (h : m ≤ M) :
    5 + bodyPrice n B m ≤ bound n B M := by
  have hu := Nat.mul_le_mul_left (200*(n+1)^3*(B+1)) (Nat.add_le_add_right h 1)
  apply le_trans _ hu
  unfold bodyPrice collectPrice stepPrice price
  ring_nf
  omega

theorem none_run (s : State) (w : Bits) (h : s.reg 0 = false :: w) (ho : s.reg 1 = []) :
    RunsTo program s ((s.set 0 w).set 1 [false]) 4 := by
  have hr := Executes.choose_no (b := .top 0) (p := someAnswer)
    (by simp [Test.eval,h]) ((dropBit_run false w s h).seq (Executes.op _ (.push 1 false)))
  rw [Op.apply,Op.cost,State.set_other _ (show 1 ≠ 0 by decide),ho] at hr
  exact hr.within

theorem some_run {n : ℕ} (ps : List (Table n)) (p : Table n) (s : State) (w : Bits) (B : ℕ)
    (h : s.reg 0 = true :: (counted (ps.map (square n)) (square n p) ++ w))
    (hb : (s.reg 0).length ≤ B) (hd : s.reg 7 = ones n) (he : workspace s) :
    RunsTo program s ((s.set 0 w).set 1 (true :: counted ps p)) (5 + bodyPrice n B ps.length) := by
  rw [h,List.length_cons] at hb
  have ht := body_run ps p (s.set 0 (counted (ps.map (square n)) (square n p) ++ w)) w B
    (State.set_here ..) (le_trans (Nat.le_succ _) hb) hd he.1 he.2.1 he.2.2.1
    he.2.2.2.1 he.2.2.2.2
  have hr := RunsTo.choose_yes (b := .top 0) (q := absent) (by simp [Test.eval,h])
    ((dropBit_run true _ s h).within.seq (ht.seq (Executes.op _ (.push 1 true)).within))
  simp only [Op.apply,Op.cost,State.set_set,State.set_here] at hr
  exact hr.mono (by omega)

theorem project_reply {n : ℕ} (a : Option (GeneratorCoset (Table n)))
    (s : State) (w : Bits) (B M : ℕ)
    (h : s.reg 0 = (Payload.cosetCodec (n*n)).option.put (expand a) ++ w)
    (hb : (s.reg 0).length ≤ B) (hm : ∀ b, a = some b → b.generators.length ≤ M)
    (hd : s.reg 7 = ones n) (he : workspace s) :
    RunsTo program s ((s.set 0 w).set 1 ((Payload.cosetCodec n).option.put a)) (bound n B M) := by
  cases a with
  | none =>
    refine (none_run s w h he.2.1).mono ?_
    exact le_trans (by omega) (body_le n B 0 M (Nat.zero_le _))
  | some z =>
    exact (some_run z.generators z.rep s w B h hb hd he).mono
      (body_le n B _ M (hm _ rfl))

end GI.RAM.Window.Projection
