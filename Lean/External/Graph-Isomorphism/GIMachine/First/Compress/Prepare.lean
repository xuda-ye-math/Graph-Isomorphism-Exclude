module

public import GIMachine.First.Compress.Block

@[expose] public section

/-!
# Encoding the three input lists

The header is retained in register 17. The two cosets are encoded
after the generator list, so they precede it on the target stack.
-/

namespace GI.RAM.First.Compress

open Window WindowInput GI.Faithful

variable {n : ℕ} (gs : List (Window.Table n)) (a b : GeneratorCoset (Window.Table n))

def prepare := Program.seq (readUnary 0 17)
  (.seq encodeList (.seq convertCoset convertCoset))

def prepareCost (n m l r : ℕ) :=
  1+(4*n+3)+(1+(880*(n+1)^4*m+32)+(1+900*(n+1)^4*(l+1)+900*(n+1)^4*(r+1)))

theorem prepare_run (s : State) (hl : low s) :
    RunsTo prepare (s.set 0 (raw gs a b)) ((keep s n).set 1 (source gs a b))
      (prepareCost n gs.length a.generators.length b.generators.length) := by
  let rest := (Codec.permutation n).list.put gs ++
    ((Payload.cosetCodec n).put a ++ (Payload.cosetCodec n).put b)
  have head := readUnary_exec (s.set 0 (raw gs a b)) (show 0 ≠ 17 by decide)
    n rest (State.set_here ..)
  rw [State.set_set,State.set_other _ (show 17 ≠ 0 by decide),hl 17 (by decide),
    List.append_nil,State.swap_set _ (show 0 ≠ 17 by decide)] at head
  have hd : emptyList s := by
    unfold emptyList emptyTable emptyDigits emptySearch
    repeat' first | exact hl _ (by decide) | constructor
  have hlist := encodeList_run gs ((Payload.cosetCodec n).put a ++ (Payload.cosetCodec n).put b)
    ((keep s n).set 0 rest) (State.set_here ..) hd
  let restB := (Payload.cosetCodec n).put b
  let u := ((keep s n).set 0 ((Payload.cosetCodec n).put a ++ restB)).set 1 (tagged 10 both gs)
  let v := ((keep s n).set 0 restB).set 1 (groupBits a.generators a.rep ++ tagged 10 both gs)
  have h₀ : (keep s n).reg 0 = [] := hl 0 (by decide)
  have h₁ : (keep s n).reg 1 = [] := hl 1 (by decide)
  rw [State.set_set,State.set_other _ (show 1 ≠ 0 by decide),h₁,List.append_nil] at hlist
  have left := convertCoset_run a.generators a.rep restB u (by
    change (_ ++ _) ++ _ = _
    rw [List.append_assoc]) hd rfl
  have right := convertCoset_run b.generators b.rep [] v (by rw [List.append_nil]; rfl) hd rfl
  unfold u at left
  unfold v at right
  simp (disch := decide) only [set_order,State.set_set,State.set_here] at left right
  rw [State.set_eq _ h₀] at right
  exact head.within.seq (hlist.seq (left.seq right))

end GI.RAM.First.Compress
