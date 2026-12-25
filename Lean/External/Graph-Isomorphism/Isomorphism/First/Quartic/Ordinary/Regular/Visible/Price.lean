module

public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Engine
public import Isomorphism.First.Quartic.Ordinary.Regular.Target
public import Isomorphism.First.Quartic.Ordinary.Exit.Top

@[expose] public section

/-!
# A common polynomial for the two exit programs

The ordinate Y bounds the degree parameter, the root measure, the
measure of the child and the scale. The caller may instantiate Y by
any fixed power of the global input bound. The saved word in register
34 + m lies strictly below the scratch region of the formula compiler.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Exit

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful
open GI.Quartic.Large.Linear.Engine (Traversal Sample)
open GI.Quartic.Large.Linear.Engine.Gate (Input Receipt probe decode)
open GI.Quartic.Large.Replay (record record_length)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch)

set_option exponentiation.threshold 40000

variable (W : Traversal) (m p : ℕ)

def engine : Engine where
  probe := (probe W (m+3)).code
  process := (decode W (m+3)).code
  A := 1 + (probe W (m+3)).A + (decode W (m+3)).A
  b := p * (39552 * (1 + (probe W (m+3)).b + (decode W (m+3)).b))

private theorem available {d : ℕ} (s : Context m d) (w : Bits) :
    Ports (6+(m+3)) (s.base.set (34+m) w) := by
  constructor
  · intro i hi
    rw [State.set_other _ (show i ≠ 34+m by omega)]
    exact s.ports.1 _ hi
  intro i hi
  rw [State.set_other _ (show i ≠ 34+m by omega)]
  exact s.ports.2 _ (by omega)

private theorem degree {d : ℕ} (s : Context m d) (w : Bits) :
    (s.base.set (34+m) w).reg 26 = Codec.nat.put d := by
  rw [State.set_other _ (show 26 ≠ 34+m by omega)]
  exact s.degree

private theorem cost {Y d : ℕ} {v r : Bits}
    (h : 2 ≤ Y) (hd : d ≤ Y) (hv : v.length ≤ Y^9) (hr : r.length ≤ Y^39546) :
    2+d+Y+(record r v).length ≤ Y^39552 := by
  have hy := Nat.le_self_pow (by decide : 39546 ≠ 0) Y
  have hq := Nat.pow_le_pow_right (show 0 < Y by omega) (by decide : 9 ≤ 39546)
  have hm : 8 ≤ Y^6 := (by decide : 8 ≤ 2^6).trans (Nat.pow_le_pow_left h 6)
  have ht := Nat.mul_le_mul_left (Y^39546) hm
  rw [record_length,show 39552 = 39546+6 by decide,Nat.pow_add]
  omega

variable {N : ℕ}

private theorem pay (h : 2 ≤ N^p) {T A b : ℕ} (ht : T ≤ (N^p)^39552)
    (ha : A ≤ 1 + (probe W (m+3)).A + (decode W (m+3)).A)
    (hb : b ≤ 1 + (probe W (m+3)).b + (decode W (m+3)).b) :
    A * T^b ≤ (engine W m p).bound N := by
  have hu := Nat.one_le_pow 39552 (N^p) (by omega)
  unfold Engine.bound engine
  dsimp only
  rw [Nat.pow_mul,Nat.pow_mul]
  exact Nat.mul_le_mul ha ((Nat.pow_le_pow_left ht _).trans (Nat.pow_le_pow_right hu hb))

theorem word_bound (h : 2 ≤ N^p) {v : Bits} (hv : v.length ≤ (N^p)^39546) :
    v.length ≤ (engine W m p).bound N := by
  have hx := hv.trans (Nat.pow_le_pow_right (show 0 < N^p by omega) (by decide : 39546 ≤ 39552))
  simpa only [pow_one,one_mul] using
    pay W m p (N := N) h (T := v.length) (A := 1) (b := 1) hx (by omega) (by omega)

variable (i : GI.Quartic.Large.Linear.Engine.Gate.Input)

theorem probe_run (h : 2 ≤ N^p) (hd : i.x.d ≤ N^p) (hf : (Scales.mk i.x.d).W ≤ N^p)
    (hv : i.word.length ≤ (N^p)^9) (w : Bits) :
    Batch (engine W m p).probe (held (k := m) (d := i.x.d) i.word w) (held i.marked w)
      ((engine W m p).bound N) := by
  intro s
  have t := (probe W (m+3)).single i (N^p) hf (s.base.set (34+m) w)
    (available m s w) (degree m s w)
  have ht := cost (r := []) h hd hv (Nat.zero_le _)
  rw [record_length] at ht
  exact t.mono (pay W m p h (by omega)
    (by omega) (by omega))

theorem decode_run (z : Receipt) (h : 2 ≤ N^p)
    (hd : z.1.x.d ≤ N^p) (hf : (Scales.mk z.1.x.d).W ≤ N^p)
    (hv : z.1.word.length ≤ (N^p)^9)
    (hr : ((z.1.F.question z.1.x.hd).pureTop.wireReply z.2.val).length ≤ (N^p)^39546)
    (w : Bits) :
    Batch (engine W m p).process (held (k := m) (d := z.1.x.d) z.word w)
      (held z.output w) ((engine W m p).bound N) := by
  intro s
  have t := (decode W (m+3)).single z (N^p) hf (s.base.set (34+m) w)
    (available m s w) (degree m s w)
  exact t.mono (pay W m p h (cost h hd hv hr) (by omega) (by omega))

end GI.Quartic.OrdinaryRAM.Regular.Exit

