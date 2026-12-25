module

public import GIMachine.Graph.Controller.Tabulate
public import GIMachine.Gate.Equal

@[expose] public section

/-!
# Boolean masks

The word for a predicate is one bit per entry, in increasing order.
The lookup test consumes a private copy and restores both inputs.
-/

namespace GI.RAM.GraphControl

open Gate

variable {n key dst count scratch fee table : ℕ} {s : State} {g : Gate}

theorem mask_run (f : Fin n → Bool)
    (test : ∀ (i : Fin n) (tail : Bits),
      Holds g ((s.set dst tail).set key (ones (i.val+1))) (f i) fee)
    (hn : s.reg count = ones n) (hk : s.reg key = [])
    (hs : s.reg scratch = []) (h₁ : count ≠ key) (h₂ : count ≠ scratch)
    (h₃ : key ≠ scratch) (h₄ : key ≠ dst) :
    RunsTo (tabulate count key scratch (g.bit dst)) s
      (s.set dst (List.ofFn f ++ s.reg dst)) (tableFee n (fee+1)) := by
  have hw : Writes s key dst (g.bit dst) (fun i => [f i]) (fee+1) := by
    intro i tail
    have h := (test i tail).bit dst
    rw [State.set_other _ h₄.symm, State.set_here, State.swap_set _ h₄, State.set_set] at h
    exact h
  have eq : (List.ofFn fun i => [f i]).flatten = List.ofFn f := by
    change (List.ofFn ((fun x => [x]) ∘ f)).flatten = _
    rw [← List.map_ofFn]
    generalize List.ofFn f = xs
    induction xs <;> simp_all only [List.map_nil, List.flatten_nil, List.map_cons,
      List.flatten_cons, List.singleton_append]
  have run := tabulate_run hw hn hk hs h₁ h₂ h₃ h₄
  rw [eq] at run
  exact run

def selectBit (table key : ℕ) : Program :=
  .seq (copy table 5 6) (.seq (copy key 4 6) (.seq (.op (.pop 4)) (cancel 4 5)))

theorem selectBit_run (hc : Scratch s) (ht : external table) (hk : external key)
    (x : Fin n) (f : Fin n → Bool) (hm : s.reg table = List.ofFn f)
    (hx : s.reg key = ones (x.val+1)) :
    RunsTo (selectBit table key) s (s.set 5 ((List.ofFn f).drop x.val)) (30*n+12) := by
  unfold external at ht hk
  have a := copy_exec s (i := table) (j := 5) (k := 6)
    (by omega) (by omega) (by decide) hc.spare
  rw [hm, hc.second, List.append_nil, List.length_ofFn] at a
  let u := s.set 5 (List.ofFn f)
  have b := copy_exec u (i := key) (j := 4) (k := 6)
    (by omega) (by omega) (by decide) (by simp [u, hc.spare])
  rw [show u.reg key = ones (x.val+1) from (State.set_other _ (by omega) _).trans hx,
    show u.reg 4 = [] by simp [u,hc.first], List.append_nil, ones_length] at b
  have p : Executes (.op (.pop 4)) (u.set 4 (ones (x.val+1))) (u.set 4 (ones x.val)) 1 := by
    simpa [Op.apply, Op.cost, ones_succ] using
      Executes.op (u.set 4 (ones (x.val+1))) (.pop 4)
  have h := a.seq (b.seq (p.seq (cancel_exec _ (show 4 ≠ 5 by decide) x.val (State.set_here ..))))
  have clean : u.reg 4 = [] := by simp [u,hc.first]
  rw [State.set_set, u.set_eq clean] at h
  simp only [u, State.set_other _ (show 5 ≠ 4 by decide), State.set_here, State.set_set] at h
  exact h.within.mono (by omega)

def marked (table key : ℕ) : Gate :=
  around (selectBit table key) (clear 5) (.branch (.top 5))

theorem marked_spec (hc : Scratch s) (ht : external table) (hk : external key)
    (x : Fin n) (f : Fin n → Bool) (hm : s.reg table = List.ofFn f)
    (hx : s.reg key = ones (x.val+1)) :
    Holds (marked table key) s (f x) (32*n+16) := by
  let w := (List.ofFn f).drop x.val
  have entry : w.headD false = f x := by
    unfold w
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  have test : Holds (.branch (.top 5)) (s.set 5 w) (f x) 1 := by
    intro yes no t k tail
    obtain ⟨cost,e,h⟩ := tail
    exact ⟨_, .branch (by simpa only [Test.eval, State.set_here, entry] using e), by omega⟩
  have leave := clear_exec (s.set 5 w) 5 w (State.set_here ..)
  rw [State.set_set, s.set_eq hc.second] at leave
  exact (Holds.around (selectBit_run hc ht hk x f hm hx) test leave.within).mono
    (by simp only [w, List.length_drop, List.length_ofFn]; omega)

end GI.RAM.GraphControl
