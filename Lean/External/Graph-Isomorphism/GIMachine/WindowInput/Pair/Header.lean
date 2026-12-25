module

public import GIMachine.WindowInput.Pair.Suffix

@[expose] public section

/-!
# The square degree and generator count

One transfer reverses both the generator order and the bits of each
record. The count and the square degree are each written once.
-/

namespace GI.RAM.WindowInput.Pair

open Window

variable {n : ℕ}

def flush := Program.seq (transfer 16 1) (prependUnary 18 1)

theorem flush_run (gs : List (Table (n*n))) (s : State)
    (h₁₆ : s.reg 16 = []) (h₁₈ : s.reg 18 = []) :
    RunsTo flush ((s.set 16 (records gs).reverse).set 18 (ones gs.length))
      (s.set 1 ((Codec.permutation (n*n)).list.put gs ++ s.reg 1))
      (10*(n+1)^4*gs.length+5) := by
  let u := (s.set 16 (records gs).reverse).set 18 (ones gs.length)
  have hr := (transfer_exec u (show 16 ≠ 1 by decide) (records gs).reverse (by simp [u])).seq
    (prependUnary_exec _ (show 18 ≠ 1 by decide) gs.length (by simp [u]))
  simp (disch := decide) only [u,State.set_here,State.set_other,State.set_set,
    State.swap_set _ (show 18 ≠ 16 by decide),State.swap_set _ (show 1 ≠ 18 by decide),
    State.set_eq _ h₁₆,State.set_eq _ h₁₈,List.length_reverse,List.reverse_reverse] at hr
  change RunsTo _ _ (s.set 1 ((Codec.nat.put gs.length ++ records gs) ++ s.reg 1)) _
  rw [List.append_assoc]
  refine hr.within.mono ?_
  have hb := records_bound gs
  ring_nf at hb ⊢
  omega

def finish := Program.seq writeSuffix (.seq flush squareSize)

def pairedBits (ps : List (Table n)) (p : Table n) (qs : List (Table n)) (q : Table n) :=
  Codec.nat.put (n*n) ++ ((Codec.permutation (n*n)).list.put (generators ps qs) ++ suffixBits p q)

theorem finish_run (ps : List (Table n)) (p : Table n) (qs : List (Table n)) (q : Table n)
    (s : State) (hd : s.reg 25 = ones n) (he : emptySlots s) :
    RunsTo finish (pending ps p qs q s) (s.set 1 (pairedBits ps p qs q))
      (350*(n+1)^4*(ps.length+qs.length+1)) := by
  obtain ⟨h₁,lo,_,h₁₆,h₁₈,h₁₉,h₂₀⟩ := he
  let gs := generators ps qs
  let t := (s.set 16 (records gs).reverse).set 18 (ones gs.length)
  have hf := writeSuffix_run p q t hd lo h₁₉ h₂₀
  simp (disch := decide) only [t,State.set_other,h₁,List.append_nil,
    State.swap_set _ (show 18 ≠ 1 by decide),State.swap_set _ (show 16 ≠ 1 by decide)] at hf
  have hr := hf.seq ((flush_run gs (s.set 1 (suffixBits p q)) h₁₆ h₁₈).seq
    (squareSize_run n _ (by simp [hd]) (by simp [lo.2.1.1])
      (by simp [lo.2.1.2.1]) (by simp [lo.2.1.2.2.1])))
  simp only [State.set_here,State.set_set,gs,generators_length] at hr
  rw [pending,generators_length]
  refine hr.mono ?_
  ring_nf
  omega

end GI.RAM.WindowInput.Pair
