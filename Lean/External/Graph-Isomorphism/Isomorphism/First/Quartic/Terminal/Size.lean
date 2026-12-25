module

public import Isomorphism.First.Quartic.Terminal.Iterate

@[expose] public section

/-!
# A uniform bound for intermediate replies of active programs

A run preserves the outer registers. To bound a word, it suffices to
execute on the blank frame containing the degree register alone.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Run

open GI.RAM GI.RAM.First.Sweep GI.RAM.Formula

universe u

theorem length {ι : Type u} {B : ι → Base} {x y : ι → Bits} {l : ∀ i, List (B i).Request}
    (h : Run B x y l) :
    ∃ f : ℕ → ℕ, Poly f ∧ ∀ i n, (B i).N ≤ n → (x i).length ≤ n → (y i).length ≤ f n := by
  obtain ⟨w,h⟩ := h
  obtain ⟨b,f,hf,run⟩ := h 0 w (Nat.zero_add w).le
  refine ⟨_,(Poly.input.add (First.Stage.power Poly.input 7)).add hf,?_⟩
  intro i n hn hx
  let s := (State.initial []).set 26 (Codec.nat.put (B i).d)
  have hs : (localPort 0).prepared (B i).d s := by
    refine ⟨fun j hj => ?_,State.set_here ..⟩
    unfold s
    rw [State.set_other _ (show j ≠ 26 by omega)]
    simp only [State.initial,ite_eq_right (show j ≠ 0 by omega)]
  obtain ⟨_,step,fee⟩ := run i n hn hx s hs
  have grow := (B i).growth step
  rw [State.set_here,State.set_here] at grow
  have := Nat.pow_le_pow_left hn 7
  omega

end GI.Graph.FirstPlans.Frame.Layers.Active.Run
