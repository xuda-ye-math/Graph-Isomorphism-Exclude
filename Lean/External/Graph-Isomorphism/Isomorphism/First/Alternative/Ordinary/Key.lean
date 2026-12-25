module

public import Isomorphism.First.Alternative.Promotion.Wire
public import Isomorphism.First.Alternative.Register.Whole
public import Isomorphism.First.Alternative.Candidate.Source.Packet

@[expose] public section

/-!
# The one-coordinate key

The trivial top uses one slot even when the degree is zero. Reading
the first field of the unmodified internal request suffices to create
the key. The same two-field frame format is used for both passes.
-/

namespace GI.RAM.FrameTable.Single

open GI.Faithful GI.Faithful.Ordinary GI.Graph.FirstPlans.Alternative.Candidate.Source

variable {n : ℕ} (o : Fin n → Fin 1)

def mark := Program.seq (.op (.push 8 false)) (.op (.push 8 true))

theorem mark_run (s : State) :
    Executes mark (s.set 8 (owners o)) (s.set 8 (Promotion.key o)) 3 := by
  have h := (Executes.op (s.set 8 (owners o)) (.push 8 false)).seq
    (Executes.op _ (.push 8 true))
  simp only [Op.apply,Op.cost,State.set_here,State.set_set] at h
  exact h

def oneKey := Program.seq (retain 0 2 11) (.seq labels (.seq (clear 11) mark))

theorem oneKey_run (s : State) (rest : Bits) (h : s.reg 0 = Codec.nat.put n ++ rest)
    (h₂ : s.reg 2 = []) (h₄ : s.reg 4 = []) (h₈ : s.reg 8 = []) (h₁₁ : s.reg 11 = []) :
    RunsTo oneKey s (s.set 8 (Promotion.key o)) (49*n+27) := by
  have a := retain_run s n rest (show 0 ≠ 2 by decide) (show 0 ≠ 11 by decide)
    (by decide) h h₂ h₁₁
  have b := labels_exec o (s.set 11 (ones n)) (State.set_here ..) h₂ h₄ h₈
  rw [State.swap_set _ (show 11 ≠ 8 by decide)] at b
  have c := clear_exec ((s.set 8 (owners o)).set 11 (ones n)) 11 (ones n) (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show (s.set 8 (owners o)).reg 11 = [] from h₁₁),
    ones_length] at c
  exact (a.seq (b.seq (c.seq (mark_run o s)))).within.mono (by omega)

theorem key_length : (Promotion.key o).length = 2*n+3 := by
  rw [Promotion.key,owner_word,List.length_append,List.length_append,Codec.nat_length,
    Codec.nat_length,List.length_replicate]
  omega

end GI.RAM.FrameTable.Single
