module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Tape.Execute

@[expose] public section

/-!
# Bounding a depth-first visit

Each internal node spends one transition on entry, one on return
from the upper child and, if needed, one on return from the lower
child. Positive dimensions add across a split. At any instant a
child has at most one additional saved frame.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α β : Type} {Γ : Formula.Context α}

open GI.RAM.First.Image GI.RAM.First.Labels

variable {u v : α → Bits} {l : α → Script}

def Visit (p : Ports) (B d : ℕ) (input : Bits) (l : Script) (output : Bits) : Prop :=
  ∀ stack : Bits, ∃ n, n+3 ≤ 4*d ∧
    Path p.step ((d+1)*B + stack.length) (call input ++ stack) l (back output ++ stack) n

namespace Visit

variable {p : Ports} {B d a b : ℕ} {x y u v z w keep carry : Bits} {f g : Script}

private theorem size (d : ℕ) {u : Bits} (h : u.length ≤ B) (s : Bits) :
    (u ++ s).length ≤ (d+1)*B + s.length := by
  rw [List.length_append,Nat.succ_mul]
  omega

private theorem deeper (lt : a < d) {u : Bits} (h : u.length ≤ B) (s : Bits) :
    (a+1)*B + (u ++ s).length ≤ (d+1)*B + s.length := by
  have hd : (a+1)*B ≤ d*B := Nat.mul_le_mul_right B lt
  rw [List.length_append,Nat.succ_mul d]
  omega

theorem leaf (hd : 0 < d) (hx : (call x).length ≤ B) (hy : (back y).length ≤ B)
    (step : p.enter x f (back y)) : Visit p B d x f y := by
  intro s
  exact ⟨1,by omega,Path.once (size d hx s) (p.start step s) (size d hy s)⟩

theorem failed (lt : a < d) (hx : (call x).length ≤ B) (hy : (back y).length ≤ B)
    (hk : (call keep).length ≤ B) (openTop : p.enter x [] (call u ++ call keep))
    (upper : Visit p B a u f v) (reject : p.resume (false :: pair keep v) [] (back y)) :
    Visit p B d x f y := by
  intro s
  obtain ⟨n,hn,top⟩ := upper (call keep ++ s)
  have body := top.enlarge (deeper lt hk s)
  have closing := Path.once body.finish (p.pop reject s) (size d hy s)
  have first := p.start openTop s
  rw [List.append_assoc] at first
  refine ⟨n+1+1,by omega,?_⟩
  simpa only [List.append_nil,List.nil_append] using
    Path.step (size d hx s) first (body.append closing)

theorem split (ha : 0 < a) (hb : 0 < b) (sum : a+b = d)
    (hx : (call x).length ≤ B) (hy : (back y).length ≤ B)
    (hk : (call keep).length ≤ B) (hc : (back carry).length ≤ B)
    (openTop : p.enter x [] (call u ++ call keep)) (upper : Visit p B a u f v)
    (openBottom : p.resume (false :: pair keep v) [] (call z ++ back carry))
    (lower : Visit p B b z g w) (restore : p.resume (true :: pair carry w) [] (back y)) :
    Visit p B d x (f ++ g) y := by
  intro s
  obtain ⟨n,hn,top⟩ := upper (call keep ++ s)
  obtain ⟨m,hm,bot⟩ := lower (back carry ++ s)
  have left := top.enlarge (deeper (show a < d by omega) hk s)
  have right := bot.enlarge (deeper (show b < d by omega) hc s)
  have closing := Path.once right.finish (p.pop restore s) (size d hy s)
  have middle := p.pop openBottom s
  have first := p.start openTop s
  rw [List.append_assoc] at first middle
  have second := Path.step left.finish middle (right.append closing)
  refine ⟨n+(m+1+1)+1,by omega,?_⟩
  simpa only [List.append_nil,List.nil_append] using
    Path.step (size d hx s) first (left.append second)

end Visit

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

