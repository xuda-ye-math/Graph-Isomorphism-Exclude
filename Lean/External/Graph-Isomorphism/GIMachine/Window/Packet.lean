module

public import GIMachine.Window.Accounting
public import GIMachine.WindowInput.Convert

@[expose] public section

/-!
# A uniform bit program for the local binary stabilizer problem

The request and reply use only the project's own unary permutation
codec. The closed program pays for both conversions and has an
internal version restoring the memory and all caller registers.
-/

noncomputable section

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window Stacks

theorem vacant.input_ready {k : ℕ} {s : State} (h : vacant k s) :
    WindowInput.ready s := fun i _ hi => h i (.inl (by omega))

def service (k : ℕ) := Program.seq WindowInput.convert (decoded k)

def coefficient (k : ℕ) := factor (ports k) + 101202

theorem service_actual (q : Task) (k : ℕ)
    {s : State} (h : vacant k s) :
    RunsTo (service k) (s.set 0 q.encode) (s.set 1 (q.respond (Bridge.algorithm.run q).1))
      (coefficient k * (charge q)^120) := by
  have he := WindowInput.convert_run q [] (s.set 0 q.encode) (by simp)
    (show WindowInput.ready _ from fun i hi hu => by
      rw [State.set_other _ (show i ≠ 0 by omega)]
      exact h.input_ready i hi hu)
  rw [State.set_set,State.set_eq _ (h 0 (.inl (by decide))),
    State.set_other _ (show 1 ≠ 0 by decide),h 1 (.inl (by decide)),List.append_nil] at he
  exact (he.seq (decoded_actual q k h)).mono (account q (factor (ports k)))

theorem initial_vacant (k : ℕ) : vacant k (State.initial []) :=
  fun i _ => by simp [State.initial]

theorem service_run (q : Task) (k c : ℕ) (hp : Bridge.algorithm.Priced c)
    {s : State} (h : vacant k s) :
    RunsTo (service k) (s.set 0 q.encode) (s.set 1 (q.respond (Bridge.algorithm.run q).1))
      (coefficient k * (2*q.bound c)^120) :=
  (service_actual q k h).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (charge_le q c hp) _))

theorem expose_run {p : Program} {u v : Bits} {c C : ℕ}
    (h : RunsTo p ((State.initial []).set 0 u) ((State.initial []).set 1 v) c)
    (hC : u.length + c + v.length ≤ C) : RunsIn p u v C := by
  rw [initial_word] at h
  exact h.application (State.set_here _ 1 v) hC

theorem standalone_actual (q : Task) (k : ℕ) :
    RunsIn (service k) q.encode (q.respond (Bridge.algorithm.run q).1)
      ((factor (ports k) + 101204) * (charge q)^120) := by
  exact expose_run (service_actual q k (initial_vacant k))
    (include_io q (factor (ports k)) (Bridge.correct q))

theorem standalone (q : Task) (k c : ℕ) (hp : Bridge.algorithm.Priced c) :
    RunsIn (service k) q.encode (q.respond (Bridge.algorithm.run q).1)
      ((factor (ports k) + 101204) * (2*q.bound c)^120) :=
  (standalone_actual q k).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (charge_le q c hp) _))

theorem packets :
    ∃ (p : Program) (C c : ℕ), 0 < C ∧ ∀ q : Task, ∃ r : q.Reply,
      q.Valid r ∧ RunsIn p q.encode (q.respond r) (C * (2*q.bound c)^120) := by
  obtain ⟨c,hp⟩ := Bridge.priced
  have ht (k : ℕ) : 0 < factor (ports k) + 101204 := by omega
  exact ⟨service 0,factor (ports 0)+101204,c,ht 0,fun q =>
    ⟨(Bridge.algorithm.run q).1,Bridge.correct q,standalone q 0 c hp⟩⟩

theorem service_direct {d k : ℕ} (x : Input d) (hd : 5 ≤ d)
    (hs : x.degree ≤ ceiling d k) (j c : ℕ) (hp : Bridge.algorithm.Priced c)
    {s : State} (h : vacant j s) :
    RunsTo (service j) (s.set 0 (task x).encode)
      (s.set 1 ((task x).respond (Bridge.algorithm.run (task x)).1))
      (coefficient j * (Scales.mk d).W^((externalExponent k c+1)*120)) :=
  (service_run (task x) j c hp h).mono (Nat.mul_le_mul_left _ (scale_cost x hd hs c))

end GI.RAM.Window
