module

public import GIMachine.First.Request.Columns

@[expose] public section

/-!
# The fixed part of each cell request

Both dimensions are available as unary counters after parsing the
header. Their binary serializations precede the correlated columns.
-/

namespace GI.RAM.First.Request

open Window WindowInput

variable {p x : ℕ}

def insert (k : ℕ) := Program.seq (copy k 3 4) (writeNumber 27)

theorem insert_run (k n : ℕ) (hk : 4 < k) (s : State)
    (h : s.reg k = ones n) (hd : emptyDigits s) :
    RunsTo (insert k) s (s.set 27 (numeral n ++ s.reg 27)) (60*(n+1)^2) := by
  have hc := copy_exec s (show k ≠ 3 by omega) hk.ne' (show 3 ≠ 4 by decide) hd.2.1
  rw [h,ones_length,hd.1,List.append_nil] at hc
  have hr := hc.within.seq (writeNumber_run 27 (by decide) n _ (State.set_here ..)
    hd.2.1 hd.2.2.1 hd.2.2.2 (by decide))
  rw [State.set_set,State.set_eq _ hd.1,State.set_other _ (show 27 ≠ 3 by decide)] at hr
  exact hr.mono (by nlinarith)

def dimensions := Program.seq (insert 25) (insert 26)

def args (ps : List (Window.Table p × Window.Table x)) :=
  numeral p ++ (numeral x ++ packed ps)

theorem args_length (ps : List (Window.Table p × Window.Table x)) :
    (args ps).length ≤ 100*(p+x+1)^2*(ps.length+1) := by
  rw [args,packed,joined,List.length_append,List.length_append,List.length_append,Codec.nat_length]
  have hb := stream_length ps
  have hp := numeral_bound p
  have hx := numeral_bound x
  unfold width at hb
  ring_nf at hb ⊢
  omega

theorem dimensions_run (ps : List (Window.Table p × Window.Table x)) (s : State)
    (hx : s.reg 25 = ones x) (hp : s.reg 26 = ones p)
    (hc : s.reg 27 = packed ps) (hd : emptyDigits s) :
    RunsTo dimensions s (s.set 27 (args ps)) (125*(p+x+1)^2) := by
  have hr := (insert_run 25 x (by decide) s hx hd).seq
    (insert_run 26 p (by decide) _ (by simp [hp]) hd)
  rw [State.set_here,State.set_set,hc] at hr
  refine hr.mono ?_
  ring_nf
  omega

def parse := Program.seq (readUnary 0 26) (readUnary 0 25)

theorem parse_run (p x : ℕ) (w : Bits) (s : State)
    (h : s.reg 0 = Codec.nat.put p ++ (Codec.nat.put x ++ w))
    (h₂₅ : s.reg 25 = []) (h₂₆ : s.reg 26 = []) :
    RunsTo parse s (((s.set 0 w).set 25 (ones x)).set 26 (ones p)) (4*p+4*x+7) := by
  have hr := (readUnary_exec s (show 0 ≠ 26 by decide) p _ h).seq
    (readUnary_exec _ (show 0 ≠ 25 by decide) x w (by simp))
  simp (disch := decide) only [State.set_other,set_order,State.set_set,h₂₅,h₂₆,
    List.append_nil] at hr
  exact hr.within.mono (by omega)

def header (ps : List (Window.Table p × Window.Table x)) :=
  Codec.nat.put p ++ (Codec.nat.put x ++ (Codec.nat.put ps.length ++ pairs ps))

def fixed (ps : List (Window.Table p × Window.Table x)) (s : State) :=
  ((s.set 25 (ones x)).set 26 (ones p)).set 27 (args ps)

def extract := Program.seq parse (.seq serialize dimensions)

theorem extract_run (ps : List (Window.Table p × Window.Table x)) (w : Bits) (s : State)
    (h : s.reg 0 = header ps ++ w) (hd : emptyList s)
    (h₂₅ : s.reg 25 = []) (h₂₆ : s.reg 26 = []) (h₂₇ : s.reg 27 = []) :
    RunsTo extract s (fixed ps (s.set 0 w)) (1800*(p+x+1)^4*(ps.length+1)) := by
  simp only [header,List.append_assoc] at h
  have hp := parse_run p x _ s h h₂₅ h₂₆
  let u := ((s.set 0 (Codec.nat.put ps.length ++ (pairs ps ++ w))).set 25 (ones x)).set 26 (ones p)
  have hs := hp.seq ((serialize_run ps w u (by simp [u]) hd (by simp [u,h₂₇])).seq
    (dimensions_run ps ((u.set 0 w).set 27 (packed ps)) (by simp [u]) (by simp [u])
      (by simp) hd.1.2.1))
  simp (disch := decide) only [u,set_order,State.set_set] at hs
  refine hs.mono ?_
  have hq : (p+x+1)^2 ≤ (p+x+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hu := Nat.le_self_pow (by decide : 4 ≠ 0) (p+x+1)
  rw [Nat.mul_succ,Nat.mul_assoc 1700,Nat.mul_assoc 1800]
  omega

end GI.RAM.First.Request
