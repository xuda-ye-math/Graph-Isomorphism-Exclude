module

public import Isomorphism.First.Alternative.Short.Compress.Read

@[expose] public section

/-!
# Four-list compression as a register-zero program

A single polynomial bound suffices for all scratch-bank locations.
The relocation preserves every register other than zero, including
the return channels of a live short request.
-/

namespace GI.RAM.First.FourLists

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (w : Faithful.Payload) (s : State),
      high k s → RunsTo (P k) (s.set 0 w.encode) (s.set 0 (compact w).encode)
        (A*(w.encode.length+1)^b) :=
  Restrict.single_program (fields id (Restrict.input Faithful.Payload.encode))

end GI.RAM.First.FourLists

namespace GI.Faithful.Short

open GI.RAM

theorem compress_uniform :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k d (r : Short d) (s : State),
      (∀ i, 32+k ≤ i → s.reg i = []) →
      RunsTo (P k) (s.set 0 r.raw.encode) (s.set 0 r.internal.payload.encode)
        (A*(r.raw.encode.length+1)^b) := by
  obtain ⟨P,A,b,H⟩ := First.FourLists.program
  refine ⟨fun k => P (k+2),A,b,?_⟩
  intro k d r s hh
  have h := H (k+2) r.raw s (fun i hi => hh i (by omega))
  rw [r.raw_compressed] at h
  exact h

theorem compress_program (k : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ d (r : Short d) (s : State),
      (∀ i, i ≤ 25 → s.reg i = []) → (∀ i, 32+k ≤ i → s.reg i = []) →
      RunsTo p (s.set 0 r.raw.encode) (s.set 0 r.internal.payload.encode)
        (A*(r.raw.encode.length+1)^b) := by
  obtain ⟨P,A,b,H⟩ := compress_uniform
  exact ⟨P k,A,b,fun d r s _ => H k d r s⟩

end GI.Faithful.Short
