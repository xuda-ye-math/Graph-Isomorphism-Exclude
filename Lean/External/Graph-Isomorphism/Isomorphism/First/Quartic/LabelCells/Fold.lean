module

public import Isomorphism.First.Quartic.LabelCells.Segment

@[expose] public section

/-!
# The complete one-register conjunction

The ambient packet and the reversed list of operands occupy two
adjacent registers. The machine initializes both registers by reading
the argument and empties them before returning the compressed answer.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables GI.RAM.Formula GI.RAM.First.Labels

variable (B : Base) {deg k : ℕ} (E : First.Meet.Engine deg)

def source (l : List (Answer B.G)) :=
  pair (table B) (pair (bundle B.W l) (B.showAnswer (Orbit.start B.R)))

noncomputable def program :=
  Block.seq (.basic (Driver.restore (30+deg) 0 1))
    (.seq (.basic (Driver.restore (30+(deg+1)) 0 1))
      (.seq (.loop (test deg) (step E)) (.basic (clear (30+deg)))))

noncomputable def charge (n : ℕ) := 34*n + 19 + unitCost E n*n

theorem charge_poly : Poly (charge E) :=
  (((Poly.const 34).mul Poly.input).add (Poly.const 19)).add
    ((unitCost_poly E).mul Poly.input)

theorem clear_table (s : State) (hw : s.reg (30+deg) = []) (w v : Bits) :
    RunsTo (clear (30+deg)) ((s.set (30+deg) w).set 0 v) (s.set 0 v) (2*w.length+1) := by
  have h := clear_exec ((s.set (30+deg) w).set 0 v) (30+deg) w
    (by simp (disch := omega) only [State.set_other,State.set_here])
  rw [State.swap_set _ (show 0 ≠ 30+deg by omega),State.set_set,State.set_eq _ hw] at h
  exact h.within

theorem complete (hk : deg+5 ≤ k) (l : List (Answer B.G))
    (hl : ∀ x ∈ l, Compact B.p x) {n : ℕ} (hn : B.N ≤ n) (hx : (source B l).length ≤ n)
    (s : State) (hs : (localPort deg).prepared B.d s) :
    LocalRun (port k B.W B.f) (program E) (s.set 0 (source B l))
      (s.set 0 (B.showAnswer ((fold B l).run B.f))) ((fold B l).requests B.f) (charge E n) := by
  let u := s.set 0 []
  let v := u.set (30+deg) (table B)
  have hu : (localPort deg).prepared B.d u := by
    refine ⟨fun i hi => ?_,hs.2⟩
    unfold u
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 i hi
  have hv := Run.carry_ready hu (table B)
  have hr : Ready B deg v :=
    ⟨⟨fun i hi => hv.1 i (by omega), hv.2⟩,State.set_here ..⟩
  have zero : v.reg 0 = [] := by
    simp (disch := omega) only [v,u,State.set_other,State.set_here]
  let stack := bundle B.W l
  let seed := B.showAnswer (Orbit.start B.R)
  have hw := hu.1 (30+deg) (.inr le_rfl)
  have ht := hv.1 (30+(deg+1)) (.inr le_rfl)
  have a := Run.take_frame deg u (table B) (pair stack seed) hw (hu.1 1 (.inl (by decide)))
  have b := Run.take_frame (deg+1) v stack seed ht (hv.1 1 (.inl (by decide)))
  rw [source,pair_length,pair_length] at hx
  have count := First.Quartic.LabelCells.count_le B.W l
  have body := loop B E hk v hr zero hn (by omega) l hl
  have endStack : v.reg (31+deg) = [] := by
    rw [show 31+deg = 30+(deg+1) by omega]
    exact ht
  dsimp only [active] at body
  rw [State.set_eq _ endStack,show 31+deg = 30+(deg+1) by omega] at body
  have c := clear_table u hw (table B) (B.showAnswer ((fold B l).run B.f))
  have r := LocalRun.after a (LocalRun.after b (body.before c))
  unfold u at r
  rw [State.set_set,State.set_set] at r
  have hc := Nat.mul_le_mul_left (unitCost E n) (count.trans (show _ ≤ n by omega))
  unfold stack at r
  exact r.mono (by unfold charge; omega)

universe u

theorem fold_run {ι : Type u} (B : ι → Base) (l : ∀ i, List (Answer (B i).G))
    (hl : ∀ i, ∀ x ∈ l i, Compact (B i).p x) :
    Run B (fun i => source (B i) (l i))
      (fun i => (B i).showAnswer ((fold (B i) (l i)).run (B i).f))
      (fun i => (fold (B i) (l i)).requests (B i).f) :=
  ⟨5,fun deg _ hk =>
    let E := First.Meet.engine deg
    ⟨program E,charge E,charge_poly E,fun i _ => complete (B i) E hk (l i) (hl i)⟩⟩

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells
