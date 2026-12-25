module

public import GIMachine.First.Restrict.Read
public import GIMachine.First.Restrict.Single

@[expose] public section

/-!
# Obtaining the next layer's header

The header precedes the parent map and the current table. Its dimensions
and generator count determine exactly how many unary fields to keep.
The extracted result is prefixed by the row count for the traversal
and suffixed by the row count for the output matrix.
-/

namespace GI.RAM.First.Stage

open Formula Restrict Tables

def initial (u : Bits) :=
  let m := field u 1
  let rest := dropPairs (field u 0) m (afterFields u 2)
  Codec.nat.put m ++ (before u rest ++ Codec.nat.put m)

theorem initial_word : Word (single (id : Bits → Bits)) initial := by
  have h := input (id : Bits → Bits)
  have m := h.field (Num.const _ 1)
  have body := h.afterFields (Num.const _ 2)
  have size := (h.headField.add m).add (Num.const _ 2)
  have tail := body.afterFields ((size.mul body.headField).add (Num.const _ 1))
  exact m.put.append ((before_word h tail).append m.put)

theorem initial_eq {p m : ℕ} (ps : Columns p m) (tail : Bits) :
    initial (Request.header ps ++ tail) =
      Codec.nat.put m ++ (Request.header ps ++ Codec.nat.put m) := by
  let cols := (Packet.columnCodec p m).list.put ps
  have hh : Request.header ps = Codec.nat.put p ++ (Codec.nat.put m ++ cols) := rfl
  have hm : field (Request.header ps ++ tail) 1 = m := by
    rw [hh, List.append_assoc, field_succ, List.append_assoc, field_zero]
  have he : dropPairs (field (Request.header ps ++ tail) 0) m
      (afterFields (Request.header ps ++ tail) 2) = tail := by
    rw [hh, List.append_assoc, field_zero, after_succ, List.append_assoc, after_one]
    exact skips_pairs p m ps tail
  simp only [initial, hm, he, before_append]

structure Extract where
  code : ℕ → Program
  A : ℕ
  b : ℕ
  run : ∀ k {p m : ℕ} (ps : Columns p m) (tail : Bits) (s : State), high k s →
    s.reg 0 = Request.header ps ++ tail →
    RunsTo (code k) s (s.set 0 (Codec.nat.put m ++ (Request.header ps ++ Codec.nat.put m)))
      (A*((Request.header ps ++ tail).length+1)^b)

theorem extract_exists : Nonempty Extract := by
  obtain ⟨P,A,b,run⟩ := single_program initial_word
  refine ⟨P,A,b,?_⟩
  intro k p m ps tail s hh hu
  have e := run k (Request.header ps ++ tail) s hh
  rw [id_eq, s.set_eq hu, initial_eq] at e
  exact e

noncomputable def extract : Extract := Classical.choice extract_exists

end GI.RAM.First.Stage
