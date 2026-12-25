module

public import Isomorphism.First.Caller.Active.Run
public import GIMachine.Driver.Frames

@[expose] public section

/-!
# Carrying a framed word across an active dialogue

The preserved word occupies one register above the caller frame. The
callee sees the following word and leaves the saved prefix unchanged.
Both transformations have cost linear in the prefix length alone.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Run

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Labels GI.RAM.Formula

theorem carry_ready {d deg : ℕ} {s : State} (hs : (localPort deg).prepared d s)
    (w : Bits) : (localPort (deg+1)).prepared d (s.set (30+deg) w) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [State.set_other _ (show i ≠ 30+deg by omega)]
    exact hs.1 i (by omega)
  · change (s.set (30+deg) w).reg 26 = _
    rw [State.set_other _ (show 26 ≠ 30+deg by omega)]
    exact hs.2

theorem take_frame (deg : ℕ) (s : State) (w tail : Bits)
    (hw : s.reg (30+deg) = []) (ht : s.reg 1 = []) :
    RunsTo (Driver.restore (30+deg) 0 1) (s.set 0 (pair w tail))
      ((s.set (30+deg) w).set 0 tail) (16*w.length+7) := by
  have h := Driver.restore_exec (s.set 0 (pair w tail)) (show 30+deg ≠ 0 by omega)
    (show 30+deg ≠ 1 by omega) (by decide) w tail
    (by rw [State.set_other _ (by omega)]; exact hw)
    (by rw [State.set_other _ (by decide)]; exact ht)
    (by rw [State.set_here, Driver.frame_word]; rfl)
  rw [State.swap_set _ (show 0 ≠ 30+deg by omega),State.set_set] at h
  exact h.within

def put_frame (deg : ℕ) :=
  Program.seq (Driver.save (30+deg) 0 1) (.op (.pop 0))

theorem put_frame_run (deg : ℕ) (s : State) (w tail : Bits)
    (hw : s.reg (30+deg) = []) (ht : s.reg 1 = []) :
    RunsTo (put_frame deg) ((s.set (30+deg) w).set 0 tail)
      (s.set 0 (pair w tail)) (17*w.length+11) := by
  let t := (s.set (30+deg) w).set 0 tail
  have h := Driver.save_exec t (show 30+deg ≠ 0 by omega)
    (show 30+deg ≠ 1 by omega) (by decide) w
    (by simp (disch := omega) only [t,State.set_other,State.set_here])
    (by simp (disch := omega) only [t,State.set_other,ht])
  simp only [t,State.swap_set _ (show 0 ≠ 30+deg by omega),State.set_set,State.set_eq _ hw,
    State.set_here,Driver.frame_word] at h
  have r := h.seq (Executes.op _ (.pop 0))
  simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at r
  exact r.within.mono (by omega)

universe u

theorem withSuffix {ι : Type u} {B : ι → Base} {x y : ι → Bits}
    {l : ∀ i, List (B i).Request} (h : Run B x y l) (w : ι → Bits) :
    Run B (fun i => pair (w i) (x i)) (fun i => pair (w i) (y i)) l := by
  obtain ⟨b,h⟩ := h
  refine ⟨1+b,fun deg k hk => ?_⟩
  obtain ⟨code,f,hf,run⟩ := h (deg+1) k (by omega)
  refine ⟨.seq (.basic (Driver.restore (30+deg) 0 1)) (.seq code (.basic (put_frame deg))),
    _, ((Poly.const 33).mul Poly.input).add (hf.add (Poly.const 20)),?_⟩
  intro i n hn hx s hs
  rw [pair_length] at hx
  have hw := hs.1 (30+deg) (.inr le_rfl)
  have ht := hs.1 1 (.inl (by decide))
  have a := take_frame deg s (w i) (x i) hw ht
  have b := run i n hn (by omega) _ (carry_ready hs (w i))
  have c := put_frame_run deg s (w i) (y i) hw ht
  exact (LocalRun.after a (b.before c)).mono (by omega)

end GI.Graph.FirstPlans.Frame.Layers.Active.Run
