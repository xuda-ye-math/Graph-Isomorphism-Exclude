module

public import GIMachine.First.Restrict.Single
public import GIMachine.First.Restrict.Suffix

@[expose] public section

/-!
# A bit program for rank comparison and branch selection

A failed pair has the one-bit header false. A successful pair gives
the three logarithmic orders, the two candidate packets, and the
terminal data. The result starts with a continuation bit. When the
loop stops, a second bit records rejection or success.
-/

namespace GI.RAM.QuarticJoined

open Formula First First.Restrict

structure Choice where
  rank : ℕ
  left : ℕ
  right : ℕ
  first : Bits
  second : Bits
  pair : Bits

namespace Choice

variable (q : Choice)

def packet (a b : Bits) := Codec.nat.put a.length ++ (a ++ b)

def wire :=
  true :: (Codec.nat.put q.rank ++ (Codec.nat.put q.left ++
    (Codec.nat.put q.right ++ packet q.first (packet q.second q.pair))))

def select :=
  if q.left < q.rank then true :: q.first
  else if q.right < q.rank then true :: q.second
  else false :: true :: q.pair

def rest (w : Bits) := (afterFields w 1).drop (field w 0)

def block (w : Bits) := before (afterFields w 1) (rest w)

theorem rest_packet (a b : Bits) : rest (packet a b) = b := by
  rw [rest,packet,after_one,field_zero,List.drop_left]

theorem block_packet (a b : Bits) : block (packet a b) = a := by
  rw [block,rest_packet,packet,after_one,before_append]

def decideRanks (w : Bits) : Bits :=
  let y := w.drop 1
  let h := afterFields y 3
  if w.headD false then
    if field y 1 < field y 0 then true :: block h
    else if field y 2 < field y 0 then true :: block (rest h)
    else false :: true :: rest (rest h)
  else [false,false]

theorem decideRanks_wire : decideRanks q.wire = q.select := by
  dsimp only [decideRanks,wire]
  change (if field _ 1 < field _ 0 then _ else _) = _
  have h (w : Bits) : (true :: w).drop 1 = w := rfl
  simp only [h,field_succ,field_zero,after_succ,show ∀ w, afterFields w 0 = w from fun _ => rfl,
    block_packet,rest_packet,select]

theorem decideRanks_fail : decideRanks [false] = [false,false] := by rfl

variable {α : Type} {Γ : Context α} {w : α → Bits}

theorem rest_word (h : Word Γ w) : Word Γ (fun a => rest (w a)) :=
  (h.afterFields (Num.const _ 1)).drop h.headField

theorem block_word (h : Word Γ w) : Word Γ (fun a => block (w a)) :=
  before_word (h.afterFields (Num.const _ 1)) (rest_word h)

theorem decideRanks_word (h : Word Γ w) : Word Γ (fun a => decideRanks (w a)) :=
  let y := h.drop (Num.const _ 1)
  let data := y.afterFields (Num.const _ 3)
  h.iteTop (Word.iteLt (y.field (Num.const _ 1)) y.headField
    ((Word.bit _ true).append (block_word data))
    (Word.iteLt (y.field (Num.const _ 2)) y.headField
      ((Word.bit _ true).append (block_word (rest_word data)))
      ((Word.const _ [false,true]).append (rest_word (rest_word data)))))
    (Word.const _ [false,false])

theorem wire_length :
    q.wire.length = q.rank + q.left + q.right +
      2*q.first.length + 2*q.second.length + q.pair.length + 6 := by
  simp only [wire,packet,List.length_cons,List.length_append,Codec.nat_length]
  omega

theorem select_length : q.select.length ≤ q.first.length + q.second.length + q.pair.length + 2 := by
  unfold select
  split_ifs <;> simp only [List.length_cons] <;> omega

end Choice

structure Router where
  code : ℕ → Program
  factor : ℕ
  power : ℕ
  run : ∀ k (w : Bits) s, high k s →
    RunsTo (code k) (s.set 0 w) (s.set 0 (Choice.decideRanks w))
      (factor*(w.length+1)^power)

theorem router_exists : Nonempty Router := by
  obtain ⟨p,A,b,hp⟩ := single_program (Choice.decideRanks_word (input (id : Bits → Bits)))
  exact ⟨p,A,b,hp⟩

end GI.RAM.QuarticJoined
