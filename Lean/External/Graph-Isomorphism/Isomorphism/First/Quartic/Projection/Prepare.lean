module

public import Isomorphism.First.Quartic.Projection.Select
public import GIMachine.Graph.Rooted.Formula.Assign

@[expose] public section

/-!
# Preparing the branch tag on register zero

The input bound and the packet both contribute to the running time.
The formula reads the parameter in place and works above the suspended
request. It never overwrites registers of the caller.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula ShortRead.Second

structure Job where
  d : ℕ
  N : ℕ
  t : TopQuestion d

def ports : Context Job :=
  ⟨Bool, fun i x => if i then Codec.nat.put x.d else project x.N x.t⟩

theorem select_word : Word ports (fun x => choose x.N x.t) := by
  have hd : Word ports (fun x => Codec.nat.put x.d) := Word.input ports true
  have hn : Num ports Job.d := hd.headField.congr fun x => by
    simpa only [List.append_nil] using field_zero x.d []
  exact choose_word (d := Job.d) (N := Job.N) (t := Job.t) hn (Word.input ports false)

theorem project_size {d N : ℕ} (t : TopQuestion d) (h : t.measure ≤ N) :
    (project N t).length ≤ 2*N+1+d := by
  rw [project, List.length_append, Codec.nat_length]
  unfold TopQuestion.measure at h
  omega

theorem prepare (k : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ d N (t : TopQuestion d) (s : State),
      t.measure ≤ N → s.reg 26 = Codec.nat.put d →
      (∀ i, 33 + k ≤ i → s.reg i = []) →
      RunsTo p (s.set 0 (project N t)) (s.set 0 (choose N t)) (A * (N+2+d)^b) := by
  let reg := fun i : Bool => if i then 26 else 0
  obtain ⟨p, _, ⟨A, b, price⟩, run⟩ := select_word.assign reg (dst := 0) (base := 33+k)
    (by rintro (_ | _) <;> simp [reg]; omega) (by omega)
  refine ⟨p, A*2^b, b, ?_⟩
  intro d N t s h hd hs
  have hl := project_size t h
  have r := run (s.set 0 (project N t)) ⟨d,N,t⟩ (2*N+1+d) (by
    rintro (_ | _)
    · exact State.set_here ..
    · exact (s.set_other (by decide : 26 ≠ 0) _).trans hd)
    (by
      rintro (_ | _)
      · exact hl
      · change (Codec.nat.put d).length ≤ _
        rw [Codec.nat_length]
        omega)
    (by rw [State.set_here]; exact hl)
    (fun i hi => (s.set_other (by omega : i ≠ 0) _).trans (hs i hi))
  rw [State.set_set] at r
  refine r.mono ((price _).trans ?_)
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end GI.RAM.QuarticProjection
