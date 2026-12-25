module

public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Cursor
public import GIMachine.Table.SingleExponential.Startup
public import Isomorphism.First.Quartic.First.Linear.Peel

@[expose] public section

/-!
# Compiling a single reached turn

The tape takes the first free high register. Startup and formula
evaluation use the region above it. Register 26 is read in place.
Both temporary inputs are cleared before leaving the basic block.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source

open GI.RAM GI.RAM.Formula GI.RAM.FrameTable.Promotion
open GI.Quartic.Large.Linear (erase)

variable {ok : Source → Prop} {k : ℕ}

structure Machine (ok : Source → Prop) (k : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ (j : Cursor ok) (s : State), Ports (6+k) s → s.reg 26 = Codec.nat.put j.source.d →
    RunsTo code (s.set 0 (j.source.saved j.pre)) (s.set 0 j.out) (A * j.source.total ^ b)

namespace Cursor

def port (k : ℕ) (i : Fin 4) :=
  if i.val = 1 then 32+k else if i.val = 3 then 26 else i.val

def ready (k : ℕ) (j : Cursor ok) (s : State) :=
  ((s.set (32+k) (tape j.pre)).set 0 j.source.v).set 2 (ones j.source.scale)

variable (j : Cursor ok) {s : State} (hs : Ports (6+k) s)

theorem inputs (k : ℕ) (hd : s.reg 26 = Codec.nat.put j.source.d) :
    ∀ i : Fin 4, (ready k j s).reg (port k i) = (context ok).val i j := by
  intro i
  fin_cases i
  · rfl
  · change (ready k j s).reg (32+k) = tape j.pre
    rw [ready,State.set_other _ (by omega : 32+k ≠ 2),State.set_other _ (by omega : 32+k ≠ 0),
      State.set_here]
  · rfl
  change (ready k j s).reg 26 = _
  rw [ready,State.set_other _ (by decide : 26 ≠ 2),State.set_other _ (by decide : 26 ≠ 0),
    State.set_other _ (by omega : 26 ≠ 32+k)]
  exact hd

include hs

theorem available : Ports (6+(k+1)) (s.set (32+k) (tape j.pre)) := by
  constructor
  · intro i hi
    rw [State.set_other _ (by omega : i ≠ 32+k)]
    exact hs.1 i hi
  intro i hi
  rw [State.set_other _ (by omega : i ≠ 32+k)]
  exact hs.2 i (by omega)

theorem free : ∀ i, 33+k ≤ i → (ready k j s).reg i = [] := by
  intro i hi
  rw [ready,State.set_other _ (by omega : i ≠ 2),State.set_other _ (by omega : i ≠ 0),
    State.set_other _ (by omega : i ≠ 32+k)]
  exact hs.2 i (by omega)

theorem release :
    RunsTo (.seq (clear 2) (clear (32+k))) ((ready k j s).set 0 j.out) (s.set 0 j.out)
      (1+(2*j.source.scale+1)+(2*(tape j.pre).length+1)) := by
  rw [ready,State.swap_set _ (by decide : 2 ≠ 0),State.set_set,
    State.swap_set _ (by omega : 32+k ≠ 0)]
  have a := erase ((s.set 0 j.out).set (32+k) (tape j.pre)) 2
    (by rw [State.set_other _ (by omega : 2 ≠ 32+k),State.set_other _ (by decide : 2 ≠ 0)]
        exact hs.1 2 (by decide)) (ones j.source.scale)
  rw [ones_length] at a
  exact a.seq (erase (s.set 0 j.out) (32+k)
    (by rw [State.set_other _ (by omega : 32+k ≠ 0)]; exact hs.2 _ (by omega)) _)

end Cursor

private theorem price (A b C e m n d r N : ℕ)
    (hm : m ≤ N) (hn : n ≤ N) (hd : 2+d+r ≤ N) :
    1+17*m+(1+A*(2+d+r)^b+(1+C*(N-1+1)^e+(1+(2*r+1)+(2*n+1)))) ≤
      (A+C+30)*N^(1+b+e) := by
  have h : 0 < N := by omega
  have ha := First.Cap.scale (A := A) hd h (by omega : b ≤ 1+b+e)
  have hc := First.Cap.scale (A := C) (show N-1+1 ≤ N by omega) h (by omega : e ≤ 1+b+e)
  have ht : N ≤ N^(1+b+e) := Nat.le_self_pow (by omega) _
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem machine (k : ℕ) (next : Next ok) : Nonempty (Machine ok k) := by
  obtain ⟨p,_,⟨C,e,hC⟩,run⟩ := (Cursor.formula next).assign (Cursor.port k)
    (base := 33+k) (dst := 0) (by intro i; unfold Cursor.port; split_ifs <;> omega) (by omega)
  let f := TableScale.startup TableScale.work (k+1)
  refine ⟨⟨.seq (reverseTape k) (.seq f.code (.seq p (.seq (clear 2) (clear (32+k))))),
    f.A+C+30,1+f.b+e,?_⟩⟩
  intro j s hs hd
  have head := reverseTape_linear k s hs j.source.v j.pre
  have av := j.available hs
  let start := (s.set (32+k) (tape j.pre)).set 0 j.source.v
  have boot := f.run j.source.d start
    (by unfold start; rw [State.set_other _ (by decide : 26 ≠ 0),
      State.set_other _ (by omega : 26 ≠ 32+k)]; exact hd)
    (av.1 2 (by decide)) (av.1 3 (by decide)) (av.1 4 (by decide))
    (by
      intro i hi
      unfold start
      rw [State.set_other _ (by omega : i ≠ 0)]
      exact av.2 i (by omega))
  have step := run (j.ready k s) j _ (j.inputs k hd) j.sizes
    (by change j.source.v.length ≤ _; exact j.sizes 0) (j.free hs)
  apply (head.seq (boot.seq ((step.mono (hC _)).seq (j.release hs)))).mono
  have hm := saved_le _ j.split
  apply price
  · change (j.source.saved j.pre).length ≤ _
    omega
  · exact (show (tape j.pre).length ≤ j.source.total - 1 from j.sizes 1).trans (Nat.sub_le _ _)
  unfold total scale
  rw [TableScale.work_value]
  omega

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source
