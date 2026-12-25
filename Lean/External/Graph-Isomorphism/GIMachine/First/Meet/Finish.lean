module

public import GIMachine.First.Meet.Commands

@[expose] public section

/-!
# Removing the extra coordinate and recompressing the result

The compression step consumes a numbered coset with p original
positions. Its list may have up to (p+1)² generators. The final
movement cost follows from the register-growth bound.
-/

namespace GI.RAM.First.Meet.Engine

open Formula GI.Faithful GI.Tables

variable {G : Type} [Group G] {d p n deg : ℕ} {s : State}

theorem free_high (h : Window.vacant (deg+9) s) {j : ℕ} (hj : j ≤ 7) (w : Bits) :
    ∀ i, 34+deg ≤ i → (s.set j w).reg i = [] := by
  intro i hi
  rw [State.set_other _ (show i ≠ j by omega)]
  exact h i (.inr (by omega))

theorem compact_run {z : Option (GeneratorCoset (Perm p))}
    (hv : Window.vacant (deg+9) s) (hp : p ≤ n)
    (hz : ∀ v, z = some v → v.generators.length ≤ (n+1)^2) :
    RunsTo (.seq (Window.Compact.program (deg+9)) move)
      ((s.set 0 (tag z)).set 7 (ones p)) (s.set 0 (tag (Window.compact z)))
      (11 * finishPrice deg n + 4) := by
  have run := (Window.Compact.run_reply z _ hz hv).mono (finishPrice_bound deg hp)
  have len := Driver.register_length run 1
  rw [State.set_here,Window.Compact.source,State.set_other _ (show 1 ≠ 7 by decide),
    State.set_other _ (show 1 ≠ 0 by decide),hv 1 (.inl (by decide)),List.length_nil] at len
  have mv := move_exec s (tag (Window.compact z))
    (hv 0 (.inl (by decide))) (hv 1 (.inl (by decide))) (hv 2 (.inl (by decide)))
  exact (run.seq mv.within).mono (by unfold tag; omega)

theorem finish_run (E : Engine deg) (R : Numbered d p G) (t : Tables.Input G)
    (hv : Window.vacant (deg+9) s) (ht : s.reg (30+deg) = (t.packet R).encode)
    (hlen : (t.packet R).encode.length ≤ n) (hp : p ≤ n)
    {z : Option (GeneratorCoset (Source d G))} (hz : Compact (1+1*(p+(noExtra d).degree)) z) :
    RunsTo E.finish (s.set 0 (tag (z.map (GeneratorCoset.project (padded R)))))
      (s.set 0 (tag ((shrink R (z.map (GeneratorCoset.project (Meet.project d G)))).map
        (GeneratorCoset.project R.action)))) (E.finishFee n) := by
  have tbl (w : Bits) : (s.set 0 w).reg (30+deg) = (t.packet R).encode :=
    (State.set_other _ (by omega) _).trans ht
  have a := E.project.run (s.set 0 (tag (z.map (GeneratorCoset.project (padded R))))) (allowance n)
    (result_size R hz hp) (by rw [tbl]; exact hlen.trans (self_allowance n))
    (free_high hv (by decide) _)
  rw [tbl,State.set_here,recover_exact,State.set_set] at a
  let y := z.map (GeneratorCoset.project (reduce R))
  have b := E.size.run (s.set 0 (tag y)) (allowance n)
    (by rw [State.set_other _ (show 7 ≠ 0 by decide),hv 7 (.inl (by decide))]; exact Nat.zero_le _)
    (by rw [tbl]; exact hlen.trans (self_allowance n)) (free_high hv (by decide) _)
  rw [tbl,header_p] at b
  have c := compact_run hv hp (result_count R hz hp)
  rw [compact_exact] at c
  exact (a.seq (b.seq c)).mono (by unfold finishFee; omega)

end GI.RAM.First.Meet.Engine
