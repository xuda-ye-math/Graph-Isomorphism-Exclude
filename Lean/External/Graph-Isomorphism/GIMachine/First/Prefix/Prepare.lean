module

public import GIMachine.First.Compress.Plain

@[expose] public section

/-!
# Passing a prefix length through the generator encoder

The first compiler scratch register temporarily holds the prefix
length in unary. The degree and generators use the existing encoder.
Transferring the prefix to the numeral writer frees the scratch
register before entering the compiled procedure.
-/

noncomputable section

namespace GI.RAM.First.Prefix

open Window WindowInput

def insert (k : ℕ) := Program.seq (transfer (30+k) 3) (writeNumber 1)

def prepare (k : ℕ) := Program.seq (readUnary 0 (30+k))
  (.seq Compress.Plain.prepare (insert k))

def prep (m n r : ℕ) :=
  1+(4*m+3)+(1+Compress.Plain.prep n r+(1+(5*m+1)+40*(m+1)^2))

theorem insert_run (k m : ℕ) (w : Bits) (s : State) (hl : low s) (hh : high k s) :
    RunsTo (insert k) ((s.set (30+k) (ones m)).set 1 w)
      (s.set 1 (numeral m ++ w)) (1+(5*m+1)+40*(m+1)^2) := by
  have ht := transfer_exec ((s.set (30+k) (ones m)).set 1 w) (show 30+k ≠ 3 by omega)
    (ones m) ((State.set_other _ (by omega : 30+k ≠ 1) _).trans (State.set_here ..))
  rw [State.set_other _ (show 3 ≠ 1 by decide),State.set_other _ (show 3 ≠ 30+k by omega),
    hl 3 (by decide),ones_reverse,List.append_nil,ones_length,
    State.swap_set _ (show 1 ≠ 30+k by omega),State.set_set,State.set_eq _ (hh (30+k) le_rfl)] at ht
  have hw := writeNumber_run 1 (by decide) m ((s.set 1 w).set 3 (ones m))
    (State.set_here ..) (hl 4 (by decide)) (hl 5 (by decide)) (hl 6 (by decide)) (by decide)
  rw [State.set_set,State.set_eq _ (show (s.set 1 w).reg 3 = [] from hl 3 (by decide)),
    State.set_other _ (show 1 ≠ 3 by decide),State.set_here,State.set_set] at hw
  exact ht.within.seq hw

theorem prepare_run (k : ℕ) {N : ℕ} (m : ℕ) (gs : List (Window.Table N))
    (s : State) (hl : low s) (hh : high k s) :
    RunsTo (prepare k)
      (s.set 0 (Codec.nat.put m ++ (Codec.nat.put N ++ (Codec.permutation N).list.put gs)))
      (s.set 1 (numeral m ++ (numeral N ++ tagged 10 both gs))) (prep m N gs.length) := by
  let w := Codec.nat.put N ++ (Codec.permutation N).list.put gs
  have head := readUnary_exec (s.set 0 (Codec.nat.put m ++ w))
    (show 0 ≠ 30+k by omega) m w (State.set_here ..)
  rw [State.set_set,State.set_other _ (show 30+k ≠ 0 by omega),hh (30+k) le_rfl,
    List.append_nil,State.swap_set _ (show 0 ≠ 30+k by omega)] at head
  have hs : low (s.set (30+k) (ones m)) :=
    fun i hi => (State.set_other _ (by omega : i ≠ 30+k) _).trans (hl i hi)
  exact head.within.seq ((Compress.Plain.prepare_run gs _ hs).seq (insert_run k m _ s hl hh))

end GI.RAM.First.Prefix
