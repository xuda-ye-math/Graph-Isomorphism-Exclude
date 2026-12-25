module

public import GIMachine.Table.SingleExponential.Startup
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Compile
public import Isomorphism.First.Quartic.Ordinary.Layers.Event

@[expose] public section

/-!
# Replaying a dialogue with a specified unary scale

A source supplies the original payload and degree. The transcript
is available only through the replies already received. The replay
program reconstructs its scale on every turn and pays the specified
size on each such occurrence.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source

open GI.RAM GI.RAM.Formula GI.RAM.FrameTable.Promotion
open GI.Quartic.Large.Linear (erase)

def NextAt (c : TableScale.Scale) (ok : Source → Prop) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {x : α → Source}
    (pre rem : α → List (Bits × Bits)),
    (∀ i, ok (x i)) → (∀ i, pre i ++ rem i = (x i).log) →
    Num Γ (fun i => (x i).d) → Num Γ (fun i => c.value (x i).d) →
    Word Γ (fun i => (x i).v) → Word Γ (fun i => tape (pre i)) →
    Word Γ (fun i => event (x i).answer (rem i))

def totalAt (x : Source) (c : TableScale.Scale) :=
  2 + x.d + c.value x.d + x.v.length + x.log.length + (tape x.log).length

theorem saved_le_at (x : Source) (c : TableScale.Scale)
    {pre rem : List (Bits × Bits)} (h : pre ++ rem = x.log) :
    2 + x.d + c.value x.d + (x.saved pre).length ≤ x.totalAt c + 1 := by
  rw [saved,transcript_length,totalAt,← h]
  simp only [tape,List.flatMap_append,List.length_append]
  omega

variable {ok : Source → Prop} {k : ℕ} {c : TableScale.Scale}

structure TableMachine (c : TableScale.Scale) (ok : Source → Prop) (k : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ (j : Cursor ok) (s : State), Ports (6+k) s → s.reg 26 = Codec.nat.put j.source.d →
    RunsTo code (s.set 0 (j.source.saved j.pre)) (s.set 0 j.out) (A * (j.source.totalAt c) ^ b)

namespace Cursor

def contextAt (c : TableScale.Scale) (ok : Source → Prop) : Formula.Context (Cursor ok) where
  Key := Fin 4
  val i j :=
    match i.val with
    | 0 => j.source.v
    | 1 => tape j.pre
    | 2 => ones (c.value j.source.d)
    | _ => Codec.nat.put j.source.d

theorem formulaAt (next : NextAt c ok) : Word (contextAt c ok) out := by
  have hd : Word (contextAt c ok) (fun i => Codec.nat.put i.source.d) :=
    Word.input (contextAt c ok) (3 : Fin 4)
  exact next (x := Cursor.source) Cursor.pre Cursor.rem Cursor.valid Cursor.split
    (hd.headField.congr fun i => by simpa only [List.append_nil] using field_zero i.source.d [])
    (Word.input (contextAt c ok) (2 : Fin 4)) (Word.input (contextAt c ok) (0 : Fin 4))
    (Word.input (contextAt c ok) (1 : Fin 4))

variable (c)

theorem sizesAt (j : Cursor ok) (i : Fin 4) :
    ((contextAt c ok).val i j).length ≤ j.source.totalAt c - 1 := by
  have h := saved_le_at _ c j.split
  have hv : j.source.v.length + (tape j.pre).length ≤ (j.source.saved j.pre).length :=
    tape_length _ _
  fin_cases i
  · change j.source.v.length ≤ _
    omega
  · change (tape j.pre).length ≤ _
    omega
  · change (ones (c.value j.source.d)).length ≤ _
    rw [ones_length]
    omega
  change (Codec.nat.put j.source.d).length ≤ _
  rw [Codec.nat_length,totalAt]
  omega

def readyAt (k : ℕ) (j : Cursor ok) (s : State) :=
  ((s.set (32+k) (tape j.pre)).set 0 j.source.v).set 2 (ones (c.value j.source.d))

variable (j : Cursor ok) {s : State} (hs : Ports (6+k) s)

theorem inputsAt (k : ℕ) (hd : s.reg 26 = Codec.nat.put j.source.d) :
    ∀ i : Fin 4, (readyAt c k j s).reg (port k i) = (contextAt c ok).val i j := by
  intro i
  fin_cases i
  · rfl
  · change (readyAt c k j s).reg (32+k) = tape j.pre
    rw [readyAt,State.set_other _ (by omega : 32+k ≠ 2),State.set_other _ (by omega : 32+k ≠ 0),
      State.set_here]
  · rfl
  change (readyAt c k j s).reg 26 = _
  rw [readyAt,State.set_other _ (by decide : 26 ≠ 2),State.set_other _ (by decide : 26 ≠ 0),
    State.set_other _ (by omega : 26 ≠ 32+k)]
  exact hd

include hs

theorem freeAt : ∀ i, 33+k ≤ i → (readyAt c k j s).reg i = [] := by
  intro i hi
  rw [readyAt,State.set_other _ (by omega : i ≠ 2),State.set_other _ (by omega : i ≠ 0),
    State.set_other _ (by omega : i ≠ 32+k)]
  exact hs.2 i (by omega)

theorem releaseAt :
    RunsTo (.seq (clear 2) (clear (32+k))) ((readyAt c k j s).set 0 j.out) (s.set 0 j.out)
      (1+(2*c.value j.source.d+1)+(2*(tape j.pre).length+1)) := by
  rw [readyAt,State.swap_set _ (by decide : 2 ≠ 0),State.set_set,
    State.swap_set _ (by omega : 32+k ≠ 0)]
  have a := erase ((s.set 0 j.out).set (32+k) (tape j.pre)) 2
    (by rw [State.set_other _ (by omega : 2 ≠ 32+k),State.set_other _ (by decide : 2 ≠ 0)]
        exact hs.1 2 (by decide)) (ones (c.value j.source.d))
  rw [ones_length] at a
  exact a.seq (erase (s.set 0 j.out) (32+k)
    (by rw [State.set_other _ (by omega : 32+k ≠ 0)]; exact hs.2 _ (by omega)) _)

end Cursor

private theorem turn_price (A b C e m n d r N : ℕ)
    (hm : m ≤ N) (hn : n ≤ N) (hd : 2+d+r ≤ N) :
    1+17*m+(1+A*(2+d+r)^b+(1+C*(N-1+1)^e+(1+(2*r+1)+(2*n+1)))) ≤
      (A+C+30)*N^(1+b+e) := by
  have h : 0 < N := by omega
  have ha := First.Cap.scale (A := A) hd h (by omega : b ≤ 1+b+e)
  have hc := First.Cap.scale (A := C) (show N-1+1 ≤ N by omega) h (by omega : e ≤ 1+b+e)
  have ht : N ≤ N^(1+b+e) := Nat.le_self_pow (by omega) _
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem machineAt (k : ℕ) (next : NextAt c ok) : Nonempty (TableMachine c ok k) := by
  obtain ⟨p,_,⟨C,e,hC⟩,run⟩ := (Cursor.formulaAt next).assign (Cursor.port k)
    (base := 33+k) (dst := 0) (by intro i; unfold Cursor.port; split_ifs <;> omega) (by omega)
  let f := TableScale.startup c (k+1)
  refine ⟨⟨.seq (reverseTape k) (.seq f.code (.seq p (.seq (clear 2) (clear (32+k))))),
    f.A+C+30,1+f.b+e,?_⟩⟩
  intro j s hs hd
  have head := reverseTape_linear k s hs j.source.v j.pre
  have free := j.available hs
  have boot := f.run j.source.d ((s.set (32+k) (tape j.pre)).set 0 j.source.v)
    (by rw [State.set_other _ (by decide : 26 ≠ 0),State.set_other _ (by omega : 26 ≠ 32+k)]
        exact hd)
    (free.1 2 (by decide)) (free.1 3 (by decide)) (free.1 4 (by decide)) (by
      intro i hi
      rw [State.set_other _ (by omega : i ≠ 0)]
      exact free.2 i (by omega))
  have step := run (Cursor.readyAt c k j s) j _ (j.inputsAt c k hd) (j.sizesAt c)
    (by change j.source.v.length ≤ _; exact j.sizesAt c 0) (j.freeAt c hs)
  apply (head.seq (boot.seq ((step.mono (hC _)).seq (j.releaseAt c hs)))).mono
  have hm := saved_le_at _ c j.split
  apply turn_price
  · change (j.source.saved j.pre).length ≤ _
    omega
  · exact (show (tape j.pre).length ≤ j.source.totalAt c - 1 from j.sizesAt c 1).trans
      (Nat.sub_le _ _)
  unfold totalAt
  omega

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source
