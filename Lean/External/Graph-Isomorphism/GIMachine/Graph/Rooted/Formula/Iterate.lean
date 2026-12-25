module

public import GIMachine.Graph.Rooted.Formula.Arithmetic

@[expose] public section

/-!
# Bounded iteration of a word formula

Each pass reads the current word and writes its successor in reverse
order to an empty scratch register. Clearing the old word and moving
the scratch word back restores the layout. A common length bound on
the orbit gives a single polynomial budget for every pass.
-/

namespace GI.RAM.Formula

private def updateWord (a tmp : ℕ) (p : Program) : Program :=
  .seq p (.seq (clear a) (transfer tmp a))

private theorem updateWord_run {s : State} {a tmp fee cap : ℕ} {p : Program}
    {u v : Bits} (hat : a ≠ tmp) (ht : s.reg tmp = [])
    (hu : u.length ≤ cap) (hv : v.length ≤ cap)
    (hp : RunsTo p (s.set a u) ((s.set a u).set tmp v.reverse) fee) :
    RunsTo (updateWord a tmp p) (s.set a u) (s.set a v) (fee + 7*cap + 4) := by
  have erase := clear_exec ((s.set a u).set tmp v.reverse) a u (by simp [hat])
  rw [State.swap_set _ hat.symm,State.set_set] at erase
  have move := transfer_exec ((s.set a []).set tmp v.reverse) hat.symm _ (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show (s.set a []).reg tmp = [] by simp [hat.symm,ht]),
    State.set_other _ hat,State.set_here,List.append_nil,List.reverse_reverse,
    State.set_set,List.length_reverse] at move
  exact (hp.seq (erase.within.seq move.within)).mono (by omega)

private def repeatWord (count : ℕ) (p : Program) : Program :=
  .loop (.nonempty count) (.seq (.op (.pop count)) p)

private theorem repeatWord_run {s : State} {a count n fee : ℕ} {p : Program}
    {v : ℕ → Bits} (hac : a ≠ count) (hc : s.reg count = [])
    (step : ∀ i, i < n → ∀ k, RunsTo p ((s.set count (ones k)).set a (v i))
      ((s.set count (ones k)).set a (v (i+1))) fee)
    (k i : ℕ) (hi : i+k = n) :
    RunsTo (repeatWord count p) ((s.set count (ones k)).set a (v i))
      (s.set a (v n)) (k*(fee+3)+1) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    rw [ones_zero,State.set_eq _ hc,Nat.zero_mul]
    exact (Executes.loop_stop (by simp [Test.eval,hac.symm,hc])).within
  | succ k ih =>
    have pop : Executes (.op (.pop count)) ((s.set count (ones (k+1))).set a (v i))
        ((s.set count (ones k)).set a (v i)) 1 := by
      simpa [Op.apply,Op.cost,hac.symm,ones_succ,State.swap_set _ hac] using
        Executes.op ((s.set count (ones (k+1))).set a (v i)) (.pop count)
    have h := RunsTo.loop_step (b := .nonempty count) (by simp [Test.eval,hac.symm,ones_succ])
      (pop.within.seq (step i (by omega) k)) (ih (i+1) (by omega))
    rw [Nat.succ_mul]
    exact h.mono (by omega)

variable {α : Type} {Γ : Context α} {N B : α → ℕ} {v : α → ℕ → Bits}

theorem Word.iterate (h0 : Word Γ (fun x => v x 0)) (hn : Num Γ N)
    (hstep : Word ((Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2))
      (fun z => v z.1 (z.2+1)))
    (hb : Num Γ B) (small : ∀ x i, i ≤ N x → (v x i).length ≤ B x) :
    Word Γ (fun x => v x (N x)) := by
  suffices hr : Word Γ (fun x => (v x (N x)).reverse) from
    hr.reverse.congr (fun _ => List.reverse_reverse _)
  apply h0.stage₂ hn.ones
  intro L
  let M : Layout ((Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)) := {
    reg := fun i => match i with | none => L.base | some j => L.reg j
    dst := L.base+2
    base := L.base+3
    below := by
      rintro (_ | i)
      · exact Nat.lt_add_of_pos_right (by decide)
      · exact (L.below i).trans (Nat.lt_add_of_pos_right (by decide))
    output := Nat.lt_succ_self _
    apart := by
      rintro (_ | i)
      · exact (Nat.lt_add_of_pos_right (by decide)).ne
      · exact ((L.below i).trans (Nat.lt_add_of_pos_right (by decide))).ne }
  obtain ⟨_,b,hb',bound⟩ := hb.ones.temp L
  obtain ⟨p,c,hc,run⟩ := hstep.reverse M
  let body := updateWord L.base (L.base+2) p
  have price := ((hc.comp (Poly.input.add hb')).add ((Poly.const 7).mul hb')).add (Poly.const 4)
  refine ⟨.seq (repeatWord (L.base+1) body) (transfer L.base L.dst), _,
    (((Poly.input.mul (price.add (Poly.const 3))).add ((Poly.const 5).mul hb')).add
      (Poly.const 3)),?_⟩
  intro s x t h _ hn'
  rw [ones_length] at hn'
  have hB := (bound s x t h).2
  rw [ones_length] at hB
  have le (i : ℕ) (hi : i ≤ N x) := (small x i hi).trans hB
  have step (i : ℕ) (hi : i < N x) (k : ℕ) :
      RunsTo body ((s.set (L.base+1) (ones k)).set L.base (v x i))
        ((s.set (L.base+1) (ones k)).set L.base (v x (i+1))) (c (t+b t)+7*b t+4) := by
    have temp : (s.set (L.base+1) (ones k)).reg (L.base+2) = [] := by
      rw [State.set_other _ (by omega),h.free _ (by omega)]
    apply updateWord_run (by omega) temp (le i hi.le) (le _ hi)
    let r := (s.set (L.base+1) (ones k)).set L.base (v x i)
    have ready : Ready M r (x,i) (t+b t) := by
      refine ⟨?_,?_,?_⟩
      · rintro (_ | j)
        · exact State.set_here ..
        change r.reg (L.reg j) = Γ.val j x
        have hj := L.below j
        unfold r
        rw [State.set_other _ hj.ne,State.set_other _ (by omega)]
        exact h.read j
      · rintro (_ | j)
        · exact (le i hi.le).trans (Nat.le_add_left _ _)
        exact (h.bound j).trans (Nat.le_add_right _ _)
      intro j hj
      change L.base+3 ≤ j at hj
      unfold r
      rw [State.set_other _ (by omega),State.set_other _ (by omega),h.free _ (by omega)]
    have e := run _ _ _ ready
    change RunsTo p r (r.set (L.base+2) ((v x (i+1)).reverse ++ r.reg (L.base+2))) _ at e
    rw [show r.reg (L.base+2) = [] from (State.set_other _ (by omega) _).trans temp,
      List.append_nil] at e
    exact e
  have loop := repeatWord_run (by omega) (h.free (L.base+1) (by omega)) step (N x) 0 (by omega)
  have move := transfer_exec (s.set L.base (v x (N x))) L.output.ne' _ (State.set_here ..)
  rw [State.set_set,s.set_eq (h.free _ le_rfl),State.set_other _ L.output.ne] at move
  rw [State.swap_set _ (show L.base ≠ L.base+1 by omega)]
  have ht := Nat.mul_le_mul_right (c (t+b t)+7*b t+4+3) hn'
  have hw := le (N x) le_rfl
  exact (loop.seq move.within).mono (by omega)

end GI.RAM.Formula
