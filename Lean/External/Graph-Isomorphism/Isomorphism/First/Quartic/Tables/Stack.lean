module

public import Isomorphism.First.Quartic.Tables.Price
public import Isomorphism.First.Caller.Meet.Realization
public import GIMachine.First.Seed.Program

@[expose] public section

/-!
# A fixed program for an ambient conjunction

The original table stays in its saved register. One copy is placed
next to the operand stack for use by the ordinary intersection loop
and cleared on exit. Neither the program nor the polynomial depends
on the exponent used to name the simple charts.
-/

noncomputable section

namespace GI.Quartic.Table.Intersections

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.Formula GI.Tables

def code (deg b : ℕ) : Block :=
  .seq (.basic (copy (30+deg) (30+b) 1))
    (.seq (.basic (ListedBlock.reset First.Seed.solver b))
      (.seq (.loop (ListedBlock.test b)
        (.seq (.basic (First.Listed.pop b)) (First.Meet.engine b).code))
        (.basic (clear (30+b)))))

def fee (b e n : ℕ) :=
  let h := (First.Meet.engine b).price_bound
  let unit := (h.choose + 40) * (allowance e n) ^ max 7 h.choose_spec.choose
  1 + (13*n+3) + (1 + ListedBlock.seedFee First.Seed.solver b n +
    (1 + (unit*n + 1) + (2*n+1)))

theorem fee_poly (b e : ℕ) : Poly (fee b e) := by
  let h := (First.Meet.engine b).price_bound
  have unit := (Poly.const (h.choose+40)).mul
    (First.Stage.power (allowance_poly e) (max 7 h.choose_spec.choose))
  have start := (Poly.const 1).add (((Poly.const 13).mul Poly.input).add (Poly.const 3))
  have seed : Poly (ListedBlock.seedFee First.Seed.solver b) :=
    start.add ((Poly.const _).mul (First.Stage.power (Poly.input.add (Poly.const 2)) _))
  have close := ((Poly.const 2).mul Poly.input).add (Poly.const 1)
  have calls := (unit.mul Poly.input).add (Poly.const 1)
  exact start.add (((Poly.const 1).add seed).add (((Poly.const 1).add calls).add close))

variable {deg b k d N : ℕ} {w : Graph.Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} {r : Rates} (f : w.FirstReplies h hf r)
    (hd : 5 ≤ d) (hk : b+5 ≤ k) (hb : deg < b)
    (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (s : State) (hs : (localPort b).prepared d s) (h₀ : s.reg 0 = [])
    (ht : s.reg (30+deg) = Orbits.bits w h hf)

private theorem ready (hs : (localPort b).prepared d s) :
    Orbits.Ready w h hf b (s.set (30+b) (Orbits.bits w h hf)) := by
  refine ⟨⟨fun i hi => ?_,?_⟩,State.set_here ..⟩
  · rw [State.set_other _ (by omega)]
    exact hs.1 i (by omega)
  · change (s.set _ _).reg 26 = _
    rw [State.set_other _ (by omega)]
    exact hs.2

include hk hb hv hs h₀ ht in
theorem stack_run (zs : List (Answer w.baseGroup)) (hc : ∀ z ∈ zs, Compact w.p z)
    (hc₀ : (Orbits.bits w h hf).length + 2 + d ≤ N)
    (hn : (w.firstTable h hf).measure (w.firstBase h hf) ≤ N) (hl : zs.length ≤ N) :
    let D := Listed.conjunction (w.firstBase h hf) r (w.firstTable h hf)
      ((by decide : 1 ≤ 5).trans hd) zs
    LocalRun (Resolve.rawPort k w h hf f) (code deg b)
      (s.set (31+b) (First.Listed.bundle (w.firstBase h hf) zs))
      (s.set 0 (Orbits.wire w h hf (D.run f))) (D.requests f) (fee b r.operation N) := by
  intro D
  let B := Orbits.Meet.build b k r hk
  let x := Orbits.bits w h hf
  let u := s.set (30+b) x
  let xs := First.Listed.bundle (w.firstBase h hf) zs
  let y := Orbits.wire w h hf (D.run f)
  have hat : s.reg (30+b) = [] := hs.1 _ (.inr le_rfl)
  have ht' : Orbits.Ready w h hf b u := ready s hs
  have cp := copy_exec (s.set (31+b) xs) (show 30+deg ≠ 30+b by omega)
    (show 30+deg ≠ 1 by omega) (by omega)
    (by rw [State.set_other _ (by omega)]; exact hs.1 1 (.inl (by decide)))
  rw [State.set_other _ (show 30+deg ≠ 31+b by omega),ht,
    State.set_other _ (show 30+b ≠ 31+b by omega),hat,List.append_nil,
    State.swap_set _ (show 31+b ≠ 30+b by omega)] at cp
  have init := ListedBlock.reset_run First.Seed.solver
    (ht'.set (.inr (by omega)) xs (i := 31+b))
    (by simp (disch := omega) only [u,State.set_other,h₀])
  have loop := ListedBlock.loop_run B hd w h hf f hv u ht' zs hc
    (price f _ zs hc hc₀ hn hl)
  dsimp only [First.Listed.active] at loop
  rw [State.set_eq u (show u.reg (31+b) = [] by
    rw [show u = _ from rfl,State.set_other _ (by omega)]; exact hs.1 _ (.inr (by omega)))] at loop
  have last := clear_exec (u.set 0 y) (30+b) x
    (by rw [State.set_other _ (by omega)]; exact State.set_here ..)
  rw [State.swap_set _ (show 0 ≠ 30+b by omega),show u = _ from rfl,
    State.set_set,s.set_eq hat] at last
  have all := LocalRun.after cp.within (LocalRun.after init (loop.before last.within))
  apply all.mono
  have hx : x.length ≤ N := by unfold x; omega
  change 1 + (13*x.length+3) + (1 + ListedBlock.seedFee First.Seed.solver b x.length +
    (1 + (ListedBlock.unitCost B (allowance r.operation N) * zs.length + 1) +
      (2*x.length+1))) ≤
    1 + (13*N+3) + (1 + ListedBlock.seedFee First.Seed.solver b N +
    (1 + (ListedBlock.unitCost B (allowance r.operation N) * N + 1) + (2*N+1)))
  unfold ListedBlock.seedFee
  gcongr

end GI.Quartic.Table.Intersections
