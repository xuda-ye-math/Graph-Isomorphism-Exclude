module

public import GIMachine.First.Sweep.Trim
public import GIMachine.First.Sweep.Seed

@[expose] public section

/-!
# Returning the generator list of an optional coset

The absent tag already encodes the empty list. A present reply starts
with the generator list and ends with a permutation which is discarded.
-/

namespace GI.RAM.First.Sweep

open GI.Faithful

variable {p : ℕ}

def finish := Program.branch (.top 0) (.seq (.op (.pop 0)) takeList) .skip

theorem finish_run (z : Tables.Answer (Window.Table p)) (s : State) (he : low s) :
    let b := (Payload.cosetCodec p).option.put z
    RunsTo finish (s.set 0 b) (s.set 0 ((Codec.permutation p).list.put (Tables.generators z)))
      (32*b.length+12) := by
  cases z with
  | none =>
    change RunsTo _ (s.set 0 [false]) (s.set 0 [false]) _
    exact (RunsTo.choose_no (b := .top 0) (p := .seq (.op (.pop 0)) takeList)
      (by simp [Test.eval]) (Executes.skip _).within).mono (by omega)
  | some a =>
    let w := (Codec.permutation p).put a.rep
    let g := (Codec.permutation p).list.put a.generators
    change RunsTo _ (s.set 0 (true :: (g ++ w))) (s.set 0 g) (32*(true :: (g ++ w)).length+12)
    have hp := Executes.op (s.set 0 (true :: (g ++ w))) (.pop 0)
    simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at hp
    have ht := hp.within.seq (takeList_run a.generators w _ (State.set_here ..)
      (he 1 (by decide)) (he 2 (by decide)) (he 3 (by decide)) (he 29 (by decide)))
    rw [State.set_set,State.set_here] at ht
    exact (RunsTo.choose_yes (b := .top 0) (q := .skip) (by simp [Test.eval]) ht).mono
      (by rw [List.length_cons]; omega)

end GI.RAM.First.Sweep
