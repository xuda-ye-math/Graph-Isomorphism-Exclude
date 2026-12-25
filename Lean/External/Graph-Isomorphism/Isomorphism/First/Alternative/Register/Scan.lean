module

public import Isomorphism.First.Alternative.Register.Bank

@[expose] public section

/-!
# Scanning all coordinates in descending order

The list at each coordinate is prepended to the previous result.
The final order is the ordinary order on the numbered slots.
-/

namespace GI.RAM.FrameTable

open Window

variable {n m N : ℕ} {o : Fin n → Fin m} {a : Fin m} {s : State}
    {ps rs : List (Window.Table n)} {gs : List (Window.Table n × Window.Table n)}

theorem wire_size (h : Bank o ps rs N s) (hg : Represents o a ps rs gs) :
    (wire gs).length ≤ 4*N^3 := by
  have hc : gs.length ≤ N := by
    obtain ⟨xs,ys,hx,hy,rfl⟩ := hg
    rw [List.length_append, ← hx.length_eq, ← hy.length_eq]
    simpa using (count_le ps rs []).trans (by simpa using h.length : (packet ps rs ++ []).length ≤ N)
  change (Codec.nat.put gs.length ++ output gs).length ≤ _
  rw [List.length_append,Codec.nat_length]
  have hu := output_length gs
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_left h.domain 2) hc
  rw [← Nat.pow_succ] at ht
  change _ ≤ N^3 at ht
  have hn := Nat.le_self_pow (by decide : 3 ≠ 0) N
  rw [Nat.mul_assoc] at hu
  have := h.domain
  omega

def prepend := Program.seq (transfer 1 18) (transfer 18 19)

theorem prepend_run (h : Bank o ps rs N s) (w : Bits) :
    RunsTo prepend (s.set 1 w) (s.set 19 (w ++ s.reg 19)) (10*w.length + 3) := by
  have h₁ := h.empty 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₁₈ := h.empty 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht := transfer_exec (s.set 1 w) (show 1 ≠ 18 by decide) _ (State.set_here ..)
  rw [State.set_set,State.set_eq _ h₁,State.set_other _ (show 18 ≠ 1 by decide),
    h₁₈,List.append_nil] at ht
  have he := ht.seq (transfer_exec _ (show 18 ≠ 19 by decide) _ (State.set_here ..))
  rw [State.set_set,State.set_eq _ h₁₈,State.set_other _ (show 19 ≠ 18 by decide),
    List.reverse_reverse,List.length_reverse] at he
  exact he.within.mono (by omega)

def one := Program.seq (.op (.pop 17)) (.seq compute prepend)

theorem one_run (h : Bank o ps rs N s) (ha : s.reg 17 = ones (a.val+1))
    (hg : Represents o a ps rs gs) :
    RunsTo one s ((s.set 17 (ones a.val)).set 19 (wire gs ++ s.reg 19)) (596*N^3) := by
  have ht := h.update (i := 17) (by decide) (ones a.val)
  have hp := Executes.op s (.pop 17)
  simp only [Op.cost,Op.apply,ha,ones_succ,List.tail_cons] at hp
  have he := hp.within.seq ((compute_run ht (State.set_here ..) hg).seq (prepend_run ht _))
  have hn : 1 ≤ N^3 := Nat.one_le_pow _ _ (by have := h.domain; omega)
  exact he.mono (by have := wire_size h hg; omega)

def scan := Program.loop (.nonempty 17) one

variable (l : Fin m → List (Window.Table n × Window.Table n))

def firstWords (i : ℕ) (hi : i ≤ m) :=
  (List.ofFn fun a : Fin i => wire (l (a.castLE hi))).flatten

theorem firstWords_succ (i : ℕ) (hi : i+1 ≤ m) :
    firstWords l (i+1) hi = firstWords l i (by omega) ++ wire (l ⟨i,hi⟩) := by
  simp only [firstWords, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

theorem scan_run (i : ℕ) (hi : i ≤ m) (h : Bank o ps rs N s) (hc : s.reg 17 = ones i)
    (hg : ∀ a, Represents o a ps rs (l a)) :
    RunsTo scan s ((s.set 17 []).set 19 (firstWords l i hi ++ s.reg 19)) ((596*N^3+1)*i+1) := by
  induction i generalizing s with
  | zero =>
    rw [ones_zero] at hc
    rw [State.set_eq _ hc, show firstWords l 0 hi = [] by rfl, List.nil_append, State.set_id,
      Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | succ i ih =>
    let a : Fin m := ⟨i,hi⟩
    have hh := one_run h hc (hg a)
    have ht := (h.update (i := 17) (by decide) (ones i)).update
      (i := 19) (by decide) (wire (l a) ++ s.reg 19)
    have he := RunsTo.loop_step (b := .nonempty 17) (by simp [Test.eval,hc,ones_succ])
      hh (ih (by omega) ht (by simp [a]))
    rw [State.set_here, State.swap_set _ (show 19 ≠ 17 by decide), State.set_set,
      State.set_set] at he
    rw [firstWords_succ,List.append_assoc,Nat.mul_succ]
    exact he.mono (by omega)

end GI.RAM.FrameTable
