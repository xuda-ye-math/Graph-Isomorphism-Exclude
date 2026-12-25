module

public import Isomorphism.First.Alternative.Register.List

@[expose] public section

/-!
# The exact paired list at one coordinate

The packet contains the roots followed by the denominator generators.
Their separate counts are read and combined. The resulting register
has one length field and the pairs appear in the specified order.
-/

namespace GI.RAM.FrameTable

open Window

variable {n m N : ℕ} {o : Fin n → Fin m} {a : Fin m} {s : State}

def packet (ps rs : List (Table n)) :=
  (Codec.permutation n).list.put ps ++ (Codec.permutation n).list.put rs

def wire (gs : List (Table n × Table n)) :=
  ((Codec.permutation n).pair (Codec.permutation n)).list.put gs

def collect := Program.seq (batch true) (batch false)
def finish := Program.seq (transfer 12 1) (prependUnary 14 1)
def slot := Program.seq collect finish

theorem output_length (gs : List (Table n × Table n)) :
    (output gs).length ≤ 2*(n+1)^2*gs.length := by
  induction gs with
  | nil => simp [output]
  | cons g gs ih =>
    rw [output, List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ,
      Nat.add_comm]
    exact Nat.add_le_add ih (paired_size g)

theorem count_le (ps rs : List (Table n)) (w : Bits) :
    ps.length + rs.length ≤ (packet ps rs ++ w).length := by
  simp only [packet, Codec.list, List.length_append, Codec.nat_length]
  omega

theorem finish_run (gs : List (Table n × Table n)) (s : State)
    (h₁ : s.reg 1 = []) (h₁₂ : s.reg 12 = (output gs).reverse)
    (h₁₄ : s.reg 14 = ones gs.length) :
    RunsTo finish s (((s.set 1 (wire gs)).set 12 []).set 14 [])
      (5*(output gs).length + 5*gs.length + 5) := by
  have ht := transfer_exec s (show 12 ≠ 1 by decide) _ h₁₂
  rw [h₁,List.append_nil,List.reverse_reverse,List.length_reverse] at ht
  have he := ht.seq (prependUnary_exec _ (show 14 ≠ 1 by decide) _ h₁₄)
  simp (disch := decide) only [set_order,State.set_other] at he
  rw [State.set_here,State.swap_set _ (show 14 ≠ 1 by decide),
    State.swap_set _ (show 12 ≠ 1 by decide), State.set_set] at he
  apply he.within.mono
  omega

variable {ps rs : List (Table n)} {gs zs : List (Table n × Table n)}

theorem collect_run (h : Room o a N s)
    (hg : List.Forall₂ (Record o a true) ps gs) (hz : List.Forall₂ (Record o a false) rs zs)
    (w : Bits) (hp : s.reg 0 = packet ps rs ++ w) (hw : (s.reg 0).length ≤ N)
    (h₁₂ : s.reg 12 = []) (h₁₃ : s.reg 13 = []) (h₁₄ : s.reg 14 = []) :
    RunsTo collect s (((s.set 0 w).set 12 (output (gs ++ zs)).reverse).set 14
      (ones (gs ++ zs).length)) (470*N^2*(gs ++ zs).length + 19) := by
  rw [packet,List.append_assoc] at hp
  have ha := batch_run h hg _ hp hw h₁₃
  rw [h₁₂,h₁₄,List.append_nil,List.append_nil] at ha
  let t := (Codec.permutation n).list.put rs ++ w
  have ht := (((h.move (i := 0) (by decide) t).move (i := 12) (by decide)
    (output gs).reverse).move (i := 14) (by decide) (ones ps.length))
  have hl : t.length ≤ N := by
    rw [hp, List.length_append] at hw
    exact (Nat.le_add_left _ _).trans hw
  have hb := batch_run ht hz w (by simp [t]) (by simpa using hl) h₁₃
  have he := ha.seq hb
  simp (disch := decide) only [set_order, State.set_set, State.set_other, State.set_here] at he
  rw [← ones_add, Nat.add_comm rs.length ps.length, hg.length_eq, hz.length_eq] at he
  rw [output,List.flatMap_append,List.reverse_append,List.length_append,Nat.mul_add]
  exact he.mono (by omega)

theorem price {L : ℕ} (hn : n+1 ≤ N) (hl : L ≤ N) :
    1 + (470*N^2*L + 19) + (5*(2*(n+1)^2*L) + 5*L + 5) ≤ 510*N^3 := by
  have h₁ := Nat.mul_le_mul_left (N^2) hl
  have h₂ := Nat.mul_le_mul_right L (Nat.pow_le_pow_left hn 2)
  have h₃ := Nat.le_self_pow (by decide : 3 ≠ 0) N
  rw [← Nat.pow_succ] at h₁
  ring_nf at h₁ h₂ ⊢
  omega

theorem slot_run (h : Room o a N s)
    (hg : List.Forall₂ (Record o a true) ps gs) (hz : List.Forall₂ (Record o a false) rs zs)
    (w : Bits) (hp : s.reg 0 = packet ps rs ++ w) (hw : (s.reg 0).length ≤ N)
    (h₁₂ : s.reg 12 = []) (h₁₃ : s.reg 13 = []) (h₁₄ : s.reg 14 = []) :
    RunsTo slot s ((s.set 0 w).set 1 (wire (gs ++ zs))) (510*N^3) := by
  have hc := collect_run h hg hz w hp hw h₁₂ h₁₃ h₁₄
  have he := hc.seq (finish_run (gs ++ zs) _ h.h₁ (by simp) (by simp))
  simp (disch := decide) only [set_order,State.set_set] at he
  rw [State.set_eq _ (show ((s.set 0 w).set 1 (wire (gs ++ zs))).reg 12 = [] from h₁₂),
    State.set_eq _ (show ((s.set 0 w).set 1 (wire (gs ++ zs))).reg 14 = [] from h₁₄)] at he
  have hl : (gs ++ zs).length ≤ N := by
    rw [List.length_append, ← hg.length_eq, ← hz.length_eq]
    rw [hp] at hw
    exact (count_le ps rs w).trans hw
  have hu := output_length (gs ++ zs)
  exact he.mono (by have := price h.domain hl; omega)

end GI.RAM.FrameTable
