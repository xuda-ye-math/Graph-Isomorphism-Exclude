module

public import Isomorphism.First.Alternative.Register.Emit

@[expose] public section

/-!
# Appending one register entry

Kernel generators produce a pair of their isolated action and the
original permutation. A denominator generator produces a pair with
the identity. Each append consumes exactly one input record.
-/

namespace GI.RAM.FrameTable

open Window

variable {n m N : ℕ} {o : Fin n → Fin m} {a : Fin m} {s : State}

structure Room (o : Fin n → Fin m) (a : Fin m) (N : ℕ) (s : State) : Prop where
  h₁ : s.reg 1 = []
  h₂ : s.reg 2 = []
  h₃ : s.reg 3 = []
  h₄ : s.reg 4 = []
  hs : scratch s
  owner : s.reg 8 = owners o
  key : s.reg 9 = Codec.nat.put a.val
  count : s.reg 11 = ones n
  domain : n+1 ≤ N
  slots : m+1 ≤ N
  width : (owners o).length ≤ N

theorem Room.move (h : Room o a N s) {i : ℕ} (hi : i = 0 ∨ 12 ≤ i) (w : Bits) :
    Room o a N (s.set i w) := by
  obtain ⟨h₁,h₂,h₃,h₄,⟨h₅,h₆,h₇,h₁₀⟩,ho,ha,hc,hn,hm,hl⟩ := h
  constructor <;> first | assumption | (simp (disch := omega) [scratch]; tauto)

inductive Record (o : Fin n → Fin m) (a : Fin m) : Bool → Table n → Table n × Table n → Prop
  | root {p q : Table n} (hc : Clips o a p q) : Record o a true p (q,p)
  | relation (p : Table n) : Record o a false p (p,1)

def make (root : Bool) := if root then pair clipped lookup else pair lookup .skip

theorem make_run {r : Bool} {p : Table n} {g : Table n × Table n}
    (h : Room o a N s) (hg : Record o a r p g) (w : Bits)
    (hp : s.reg 0 = (Codec.permutation n).put p ++ w) (hw : (s.reg 0).length ≤ N) :
    RunsTo (make r) s (s.set 1 (paired g)) (1+200*N^2+200*N^2) := by
  have hi := original p w h.hs hp hw h.domain
  cases hg with
  | @root p q hc =>
    have he := clipped_entry o a s h.owner h.key h.hs h.domain h.slots h.width hw p q hc w hp
    have hr := pair_run he hi h.domain h.count h.h₂ h.h₃ h.h₄
    rw [h.h₁, List.append_nil] at hr
    exact hr
  | relation p =>
    have hr := pair_run hi (identity s h.domain) h.domain h.count h.h₂ h.h₃ h.h₄
    rw [h.h₁, List.append_nil] at hr
    exact hr

def consume := Program.seq loadCount (.seq (.op (.push 2 true)) (skipFields 0 2))

theorem consume_run (h : Room o a N s) (p : Table n) (w : Bits)
    (hp : s.reg 0 = (Codec.permutation n).put p ++ w) (hw : (s.reg 0).length ≤ N) :
    RunsTo consume s (s.set 0 w) (28*N) := by
  have hc := loadCount_run s h.count h.h₂ h.h₄
  have he := Executes.op (s.set 2 (ones n)) (.push 2 true)
  simp only [Op.apply,Op.cost,State.set_here,State.set_set] at he
  rw [permutation_fields] at hp
  have hr := hc.seq (he.seq (skipFields_exec _ (show 0 ≠ 2 by decide)
    (tableValues p) w hp (by simp [tableValues,ones_succ])))
  rw [State.swap_set _ (show 2 ≠ 0 by decide),State.set_set,
    State.set_eq _ (show (s.set 0 w).reg 2 = [] from h.h₂)] at hr
  rw [hp,List.length_append] at hw
  have hl : (tableValues p).length = n+1 := by simp [tableValues]
  exact hr.within.mono (by have := h.domain; omega)

theorem paired_size (g : Table n × Table n) : (paired g).length ≤ 2*(n+1)^2 := by
  change ((Codec.permutation n).put g.1 ++ (Codec.permutation n).put g.2).length ≤ _
  rw [List.length_append, two_mul]
  exact Nat.add_le_add (table_length g.1) (table_length g.2)

def append (r : Bool) := Program.seq (make r) (.seq (transfer 1 12) consume)

theorem append_run {r : Bool} {p : Table n} {g : Table n × Table n}
    (h : Room o a N s) (hg : Record o a r p g) (w : Bits)
    (hp : s.reg 0 = (Codec.permutation n).put p ++ w) (hw : (s.reg 0).length ≤ N) :
    RunsTo (append r) s ((s.set 0 w).set 12 ((paired g).reverse ++ s.reg 12)) (450*N^2) := by
  have he := make_run h hg w hp hw
  have ht := transfer_exec (s.set 1 (paired g)) (show 1 ≠ 12 by decide) _ (State.set_here ..)
  rw [State.set_set, State.set_eq _ h.h₁, State.set_other _ (show 12 ≠ 1 by decide)] at ht
  have hc := consume_run (h.move (i := 12) (by decide) ((paired g).reverse ++ s.reg 12)) p w hp hw
  have hr := he.seq (ht.within.seq hc)
  rw [State.swap_set _ (show 12 ≠ 0 by decide)] at hr
  have hl := (paired_size g).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.domain 2))
  have hu := Nat.le_self_pow (by decide : 2 ≠ 0) N
  exact hr.mono (by have := h.domain; omega)

end GI.RAM.FrameTable
