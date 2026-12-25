module

public import Isomorphism.First.Alternative.Promotion.Flatten

@[expose] public section

/-!
# Moving a word with a shared temporary

Registers 0 through 19 form the local workspace. Register 19 is the
temporary for moves between the workspace and saved values. The
controller and driver registers from 26 onward remain available.
-/

namespace GI.RAM.FrameTable.Promotion

def Free (s : State) := ∀ i, i ≤ 19 → s.reg i = []

theorem Free.set {s : State} (h : Free s) {i : ℕ} (hi : 19 < i) (w : Bits) :
    Free (s.set i w) := by
  intro j hj
  rw [State.set_other _ (by omega : j ≠ i)]
  exact h j hj

theorem Free.ready {s : State} (h : Free s) : ready s := fun i _ hi => h i hi

theorem Free.open' {s : State} (h : Free s) : Open s :=
  ⟨⟨h 2 (by decide),h 4 (by decide),h 7 (by decide)⟩,h 1 (by decide),h 12 (by decide),
    h 13 (by decide),h 14 (by decide),h 15 (by decide)⟩

def move (i j : ℕ) := Program.seq (transfer i 19) (transfer 19 j)

variable {i j : ℕ} (s : State) (hij : i ≠ j) (hi : i ≠ 19) (hj : j ≠ 19)

include hij hi hj in
theorem move_run (w : Bits) (h : s.reg i = w) (ht : s.reg 19 = []) :
    Executes (move i j) s ((s.set i []).set j (w ++ s.reg j)) (10*w.length+3) := by
  have he := (transfer_exec s hi w h).seq
    (transfer_exec _ hj.symm w.reverse (by simp [ht]))
  simp only [State.set_set,State.set_other _ hj,State.set_other _ hij.symm,
    List.reverse_reverse,List.length_reverse] at he
  rw [State.set_eq _ (show (s.set i []).reg 19 = [] by simp [hi.symm,ht])] at he
  rw [show 10*w.length+3 = 1+(5*w.length+1)+(5*w.length+1) by omega]
  exact he

include hij hi hj in
theorem move_to (w : Bits) (h : s.reg i = []) (ht : s.reg 19 = []) :
    Executes (move i j) (s.set i w) (s.set j (w ++ s.reg j)) (10*w.length+3) := by
  have hr := move_run (s.set i w) hij hi hj w (State.set_here ..) (by simp [hi.symm,ht])
  rw [State.set_set,s.set_eq h,State.set_other _ hij.symm] at hr
  exact hr

include hij hi hj in
theorem move_empty (w : Bits) (h : s.reg i = []) (h' : s.reg j = []) (ht : s.reg 19 = []) :
    RunsTo (move i j) (s.set i w) (s.set j w) (10*w.length+3) := by
  have hr := move_to s hij hi hj w h ht
  rw [h',List.append_nil] at hr
  exact hr.within

def list {n : ℕ} (ps : List (Window.Table n)) := (Codec.permutation n).list.put ps

def key {n m : ℕ} (o : Fin n → Fin m) := Codec.nat.put m ++ owners o

variable {n m : ℕ} (o : Fin n → Fin m) (ps : List (Window.Table n))

def install := Program.seq (.op (.push 16 false)) (move 0 16)

theorem install_run (hs : Free s) :
    RunsTo install (s.set 0 (list ps)) (s.set 16 (packet ps [])) (10*(list ps).length+5) := by
  have hp := Executes.op (s.set 0 (list ps)) (.push 16 false)
  rw [Op.apply,Op.cost,State.set_other _ (show 16 ≠ 0 by decide),hs 16 (by decide),
    State.swap_set _ (show 0 ≠ 16 by decide)] at hp
  have hm := move_to (s.set 16 [false]) (show 0 ≠ 16 by decide) (by decide) (by decide)
    (list ps) (hs 0 (by decide)) (hs 19 (by decide))
  rw [State.set_here,State.set_set] at hm
  exact (hp.seq hm).within.mono (by omega)

end GI.RAM.FrameTable.Promotion
