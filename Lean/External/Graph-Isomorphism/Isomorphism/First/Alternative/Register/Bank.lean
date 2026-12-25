module

public import Isomorphism.First.Alternative.Register.Frame

@[expose] public section

/-!
# Keeping the generator packet for reuse across all coordinates

The input tables and labels stay in registers 16 and 8. Register 17
provides a descending coordinate index. The computation returns one
paired list in register 1 and retains all three registers.
-/

namespace GI.RAM.FrameTable

open Window

variable {n m N : ℕ} {o : Fin n → Fin m} {a : Fin m} {s : State}
    {ps rs : List (Window.Table n)} {gs : List (Window.Table n × Window.Table n)}

structure Bank (o : Fin n → Fin m) (ps rs : List (Window.Table n)) (N : ℕ) (s : State) : Prop where
  empty : ∀ i, i ≤ 18 → i ≠ 8 → i ≠ 11 → i ≠ 15 → i ≠ 16 → i ≠ 17 → s.reg i = []
  owner : s.reg 8 = owners o
  count : s.reg 11 = ones n
  data : s.reg 16 = packet ps rs
  domain : n+1 ≤ N
  slots : m+1 ≤ N
  width : (owners o).length ≤ N
  length : (packet ps rs).length ≤ N

theorem Bank.update (h : Bank o ps rs N s) {i : ℕ} (hi : i = 17 ∨ 19 ≤ i) (w : Bits) :
    Bank o ps rs N (s.set i w) := by
  refine ⟨?_,?_,?_,?_,h.domain,h.slots,h.width,h.length⟩
  · intro j hj h₈ h₁₁ h₁₅ h₁₆ h₁₇
    rw [State.set_other _ (show j ≠ i by omega)]
    exact h.empty _ hj h₈ h₁₁ h₁₅ h₁₆ h₁₇
  · rw [State.set_other _ (show 8 ≠ i by omega),h.owner]
  · rw [State.set_other _ (show 11 ≠ i by omega),h.count]
  · rw [State.set_other _ (show 16 ≠ i by omega),h.data]

def load : Program :=
  .seq (.op (.push 9 false)) (.seq (copy 17 9 4) (copy 16 0 4))

theorem load_run (h : Bank o ps rs N s) (ha : s.reg 17 = ones a.val) :
    RunsTo load s ((s.set 0 (packet ps rs)).set 9 (Codec.nat.put a.val)) (35*N) := by
  have h₀ := h.empty 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := h.empty 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₉ := h.empty 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have he := (Executes.op s (.push 9 false)).seq ((copy_exec ((Op.push 9 false).apply s) (show 17 ≠ 9 by decide)
    (show 17 ≠ 4 by decide) (by decide) h₄).seq (copy_exec _ (show 16 ≠ 0 by decide)
    (show 16 ≠ 4 by decide) (by decide) h₄))
  simp (disch := decide) only [Op.cost, Op.apply, State.set_here, State.set_other,
    State.set_set, set_order, h₀,h₉,ha,h.data,List.append_nil,ones_length] at he
  exact he.within.mono (by have := h.slots; have := h.length; omega)

def compute : Program := .seq load (.seq slot (clear 9))

theorem compute_run (h : Bank o ps rs N s) (ha : s.reg 17 = ones a.val)
    (hg : Represents o a ps rs gs) :
    RunsTo compute s (s.set 1 (wire gs)) (550*N^3) := by
  have h₀ := h.empty 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₉ := h.empty 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let t := (s.set 0 (packet ps rs)).set 9 (Codec.nat.put a.val)
  have ht : Room o a N t := by
    refine ⟨?_,?_,?_,?_,⟨?_,?_,?_,?_⟩,h.owner,State.set_here ..,h.count,
      h.domain,h.slots,h.width⟩ <;>
      exact h.empty _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr := represents_run hg ht [] (by simp [t]) (by simpa [t] using h.length)
    (h.empty 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h.empty 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h.empty 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have he := (load_run h ha).seq (hr.seq (clear_exec _ 9 (Codec.nat.put a.val) (by simp [t])).within)
  simp (disch := decide) only [t,set_order,State.set_set,State.set_eq _ h₀,Codec.nat_length] at he
  rw [State.set_eq _ (show (s.set 1 (wire gs)).reg 9 = [] from h₉)] at he
  have hn := Nat.le_self_pow (show 3 ≠ 0 by decide) N
  exact he.mono (by have := h.slots; omega)

end GI.RAM.FrameTable
