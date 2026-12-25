module

public import GIMachine.First.Restrict.Assemble

@[expose] public section

/-!
# Uniform polynomial programs for numbered orbit restriction

The running time is charged to the source table. The zero-based row
index fits in its row count, so it adds only a constant factor to the
polynomial. Both bounds are uniform in the group and saved register bank.
-/

namespace GI.RAM.First.Restrict

open Tables

theorem program (shorten : Bool) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) {G : Type} [Group G] {d p : ℕ}
      (R : Faithful.Numbered d p G) (t : Tables.Input G) (i : Fin t.rows) (s : State),
      high k s →
      RunsTo (P k) (s.set 0 (Codec.nat.put i.val ++ (t.packet R).encode))
        (s.set 0 (finish shorten ((t.orbit R i).packet R)).encode)
        (A*((t.packet R).encode.length+2)^b) := by
  have compiled := Job.result_word (z := id) shorten (input Job.query)
  obtain ⟨P,A,b,run⟩ := single_program compiled
  refine ⟨P,A*2^b,b,?_⟩
  intro k G inst d p R t i s hh
  let z := Job.ofInput R t i
  have h := Nat.mul_le_mul_left A (Nat.pow_le_pow_left z.size b)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at h
  exact (run k z s hh).mono h

theorem raw_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) {G : Type} [Group G] {d p : ℕ}
      (R : Faithful.Numbered d p G) (t : Tables.Input G) (i : Fin t.rows) (s : State),
      high k s →
      RunsTo (P k) (s.set 0 (Codec.nat.put i.val ++ (t.packet R).encode))
        (s.set 0 ((t.orbit R i).packet R).encode) (A*((t.packet R).encode.length+2)^b) :=
  program false

theorem short_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) {G : Type} [Group G] {d p : ℕ}
      (R : Faithful.Numbered d p G) (t : Tables.Input G) (i : Fin t.rows) (s : State),
      high k s →
      let u := t.orbit R i
      let out : Packet := ⟨p,u.rows,(u.packet R).body.1,fun a b =>
        (Tree.compress R u.cell a b).map (GeneratorCoset.project R.action)⟩
      RunsTo (P k) (s.set 0 (Codec.nat.put i.val ++ (t.packet R).encode))
        (s.set 0 out.encode) (A*((t.packet R).encode.length+2)^b) := by
  obtain ⟨P,A,b,run⟩ := program true
  refine ⟨P,A,b,?_⟩
  intro k G inst d p R t i s hh
  have result := run k R t i s hh
  rw [finish_true] at result
  exact result

end GI.RAM.First.Restrict
