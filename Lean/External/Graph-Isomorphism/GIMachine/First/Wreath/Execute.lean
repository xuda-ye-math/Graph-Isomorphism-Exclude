module

public import GIMachine.First.Wreath.Commands

@[expose] public section

/-!
# Executing the short-block request

The only state retained across the service call is the pair of sizes.
The service is not required to return shared elements for the execution
lemma. The semantic correctness of a good answer is used separately.
-/

namespace GI.RAM.First.Blocks.Engine

open GI.Faithful GI.Tables Formula

variable {G : Type} [Group G] {d p q n deg : ℕ} {s : State}
    {Q : Type*} {port : Q → State → State → Prop}

theorem space_high (hv : Window.vacant (deg+17) s) (w : Bits) :
    ∀ i, 42+deg ≤ i → (s.set 0 w).reg i = [] := by
  intro i hi
  rw [State.set_other _ (show i ≠ 0 by omega)]
  exact hv i (.inr (by omega))

theorem space_header (hv : Window.vacant (deg+17) s) (w : Bits) :
    Window.vacant (deg+17) (s.set 28 w) := by
  intro i hi
  rw [State.set_other _ (show i ≠ 28 by omega)]
  exact hv i hi

theorem prepare_run (E : Engine deg) {v : Data p q} (h : Fits v n)
    (hv : Window.vacant (deg+17) s) (hs : s.reg 28 = []) :
    RunsTo E.prepare (s.set 0 v.encode) ((s.set 28 (header p q)).set 0 (ask v.encode))
      (E.prepareFee n) := by
  have first := E.keep.run (s.set 0 v.encode) (allowance n)
    (by rw [State.set_other _ (show 28 ≠ 0 by decide),hs]; exact Nat.zero_le _)
    h.encode (space_high hv _)
  rw [State.set_here,save_eq,State.swap_set _ (show 0 ≠ 28 by decide)] at first
  have second := E.pack.run ((s.set 28 (header p q)).set 0 v.encode) (allowance n)
    h.encode (by rw [State.set_other _ (show 28 ≠ 0 by decide),State.set_here]
                 exact header_length h.degree h.arity)
    (space_high (space_header hv _) _)
  rw [State.set_here,State.set_set] at second
  exact (first.seq second).mono (by unfold prepareFee; omega)

theorem erase_run (w out : Bits) (hs : s.reg 28 = []) :
    RunsTo (clear 28) ((s.set 28 w).set 0 out) (s.set 0 out) (2*w.length+1) := by
  have h := clear_exec ((s.set 0 out).set 28 w) 28 _ (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show (s.set 0 out).reg 28 = [] by
    rw [State.set_other _ (show 28 ≠ 0 by decide),hs]),
    State.swap_set _ (show 0 ≠ 28 by decide)] at h
  exact h.within

theorem finish_run (E : Engine deg) (R : Numbered d p G) (hq : 1 ≤ q)
    (hp : p ≤ n) (ha : q ≤ n) (he : q+q*p ≤ n)
    (hv : Window.vacant (deg+17) s) (hs : s.reg 28 = [])
    {z : Option (GeneratorCoset (Source d q G))} (hz : Compact (q+q*p) z) :
    RunsTo E.finish
      ((s.set 28 (header p q)).set 0 (Meet.tag (z.map (GeneratorCoset.project (action R q)))))
      (s.set 0 (Meet.tag ((shrink R (z.map (read hq))).map (GeneratorCoset.project R.action))))
      (E.finishFee n) := by
  let t := s.set 28 (header p q)
  have ht := space_header hv (header p q)
  have tbl (w : Bits) : (t.set 0 w).reg 28 = header p q := by
    rw [State.set_other _ (show 28 ≠ 0 by decide)]
    rfl
  have bound := header_length hp ha
  have a := E.project.run (t.set 0 (Meet.tag (z.map (GeneratorCoset.project (action R q)))))
    (allowance n) (reply_length R he hz) (by rw [tbl]; exact bound) (space_high ht _)
  rw [tbl,header_first,header_second,State.set_here,recover_eq R hq,State.set_set] at a
  have b := E.size.run (t.set 0 (Meet.tag (z.map (visible R hq)))) (allowance n)
    (by rw [State.set_other _ (show 7 ≠ 0 by decide),show t.reg 7 = [] from ht 7 (.inl (by decide))]
        exact Nat.zero_le _)
    (by rw [tbl]; exact bound) (space_high ht _)
  rw [tbl,header_first] at b
  have c := Meet.Engine.compact_run (deg := deg+8) ht hp (visible_length R hq he hz)
  rw [compact_eq] at c
  exact (a.seq (b.seq (c.seq (erase_run _ _ hs)))).mono (by unfold finishFee; omega)

theorem execute (E : Engine deg) (R : Numbered d p G) (hq : 1 ≤ q)
    {v : Data p q} (h : Fits v n) (hv : Window.vacant (deg+17) s) (hs : s.reg 28 = [])
    {z : Option (GeneratorCoset (Source d q G))} (hz : Compact (q+q*p) z)
    {job : Q} (invoke : port job ((s.set 28 (header p q)).set 0 (ask v.encode))
      ((s.set 28 (header p q)).set 0 (Meet.tag (z.map (GeneratorCoset.project (action R q)))))) :
    ∃ m, Block.Eval port E.code (s.set 0 v.encode)
      (s.set 0 (Meet.tag ((shrink R (z.map (read hq))).map (GeneratorCoset.project R.action))))
      m [job] ∧ m ≤ E.price n := by
  obtain ⟨u,start,ha⟩ := E.prepare_run h hv hs
  obtain ⟨w,last,hb⟩ := E.finish_run R hq h.degree h.arity h.enlarged hv hs hz
  exact ⟨_,.seq (.basic start) (.seq (.call invoke) (.basic last)),by unfold price; omega⟩

end GI.RAM.First.Blocks.Engine
