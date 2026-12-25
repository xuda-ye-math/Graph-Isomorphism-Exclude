module

public import Isomorphism.First.Alternative.Register.Prepare

@[expose] public section

/-!
# Returning the register through the ordinary vector codec

The final count is the number of coordinates. Each component is an
ordinary coded list of pairs of permutation tables. Both the count
and the body are included in the output estimate.
-/

namespace GI.RAM.FrameTable

open Window

variable {n m N : ℕ} {o : Fin n → Fin m} {s : State}
    {ps rs : List (Window.Table n)}
    (l : Fin m → List (Window.Table n × Window.Table n))

def vector := ((((Codec.permutation n).pair (Codec.permutation n)).list).vector m).put l

theorem vector_eq : vector l = Codec.nat.put m ++ firstWords l m le_rfl := by
  simp only [vector, Codec.vector, Codec.via, Codec.list, List.length_ofFn, firstWords,
    List.flatMap_def, List.map_ofFn]
  rfl

theorem firstWords_length (h : Bank o ps rs N s) (hg : ∀ a, Represents o a ps rs (l a))
    (i : ℕ) (hi : i ≤ m) : (firstWords l i hi).length ≤ i * (4*N^3) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [firstWords_succ,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (wire_size h (hg _))

theorem words_length (h : Bank o ps rs N s) (hg : ∀ a, Represents o a ps rs (l a)) :
    (firstWords l m le_rfl).length ≤ 4*N^4 := by
  have hm := Nat.mul_le_mul_right (4*N^3) (show m ≤ N by have := h.slots; omega)
  rw [show N * (4*N^3) = 4*N^4 by ring] at hm
  exact (firstWords_length l h hg m le_rfl).trans hm

theorem vector_length (h : Bank o ps rs N s) (hg : ∀ a, Represents o a ps rs (l a)) :
    (vector l).length ≤ 5*N^4 := by
  rw [vector_eq,List.length_append,Codec.nat_length]
  have ht := words_length l h hg
  have hu := (h.slots.trans (Nat.le_self_pow (by decide : 4 ≠ 0) N))
  omega

def deliver := Program.seq (transfer 19 18) (.seq (transfer 18 1) (prependUnary 15 1))

theorem deliver_run (s : State) (h₁ : s.reg 1 = []) (h₁₅ : s.reg 15 = ones m)
    (h₁₈ : s.reg 18 = []) (h₁₉ : s.reg 19 = firstWords l m le_rfl) :
    RunsTo deliver s (((s.set 1 (vector l)).set 15 []).set 19 [])
      (10*(firstWords l m le_rfl).length + 5*m + 7) := by
  have hv := transfer_exec s (show 19 ≠ 18 by decide) _ h₁₉
  rw [h₁₈,List.append_nil] at hv
  have ht := transfer_exec ((s.set 19 []).set 18 (firstWords l m le_rfl).reverse)
    (show 18 ≠ 1 by decide) _ (State.set_here ..)
  rw [State.set_set, State.set_eq _ (show (s.set 19 []).reg 18 = [] from h₁₈),
    State.set_other _ (show 1 ≠ 18 by decide), State.set_other _ (show 1 ≠ 19 by decide),
    h₁,List.append_nil,List.reverse_reverse,List.length_reverse] at ht
  have he := hv.seq (ht.seq (prependUnary_exec _ (show 15 ≠ 1 by decide) m h₁₅))
  rw [State.set_here,← vector_eq,State.swap_set _ (show 15 ≠ 1 by decide),
    State.set_set,State.swap_set _ (show 19 ≠ 1 by decide),State.swap_set _ (show 19 ≠ 15 by decide)]
    at he
  exact he.within.mono (by omega)

def erase := Program.seq (clear 16) (.seq (clear 11) (clear 8))

theorem erase_run (s : State) (x y z : Bits) (h₈ : s.reg 8 = x) (h₁₁ : s.reg 11 = y)
    (h₁₆ : s.reg 16 = z) :
    RunsTo erase s (((s.set 8 []).set 11 []).set 16 [])
      (2*x.length + 2*y.length + 2*z.length + 5) := by
  have he := (clear_exec s 16 z h₁₆).seq
    ((clear_exec (s.set 16 []) 11 y h₁₁).seq (clear_exec _ 8 x h₈))
  rw [State.swap_set _ (show 11 ≠ 8 by decide),State.swap_set _ (show 16 ≠ 8 by decide),
    State.swap_set _ (show 16 ≠ 11 by decide)] at he
  exact he.within.mono (by omega)

end GI.RAM.FrameTable
