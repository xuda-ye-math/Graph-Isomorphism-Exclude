module

public import Isomorphism.First.Quartic.Projection.Cap
public import GIReduce.Bound.SingleExponential.Inflation.Projection

@[expose] public section

/-!
# Computing the single-exponential reserve

The first power uses the original parameter as its exponent. Its
value and the original bound are then multiplied in unary. We keep
the bound and the problem intact after the new leading field.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential

open GI.Faithful Formula First ShortRead.Second GI.SingleExponential
open GI.SingleExponential.Inflation (reserve)

def capped {d : ℕ} (N : ℕ) (t : TopQuestion d) :=
  Codec.nat.put (reserve d N) ++ project N t

theorem parse_capped {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    (h : Word Γ (fun a => capped (N a) (t a))) :
    Num Γ (fun a => reserve (d a) (N a)) ∧ Word Γ (fun a => project (N a) (t a)) :=
  ⟨h.headField.congr fun _ => field_zero _ _,
    (h.afterFields (Num.const _ 1)).congr fun _ => First.Restrict.after_one _ _⟩

def rawCap (x : Job) := Codec.nat.put x.d ++ project x.N x.t

def scaleCap (x : Job) := Codec.nat.put (workScale x.d) ++ project x.N x.t

theorem raw_cap_word : Word ports rawCap := by
  exact (Word.input ports true).append (Word.input ports false)

theorem scale_cap_word :
    Word (Restrict.single scaleCap) (fun x => capped x.N x.t) := by
  have h := Restrict.input scaleCap
  have hf : Num (Restrict.single scaleCap) (fun x => (workScale x.d)) :=
    h.headField.congr fun _ => field_zero _ _
  have raw : Word (Restrict.single scaleCap) (fun x => project x.N x.t) :=
    (h.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  have hn := (parse_project (d := Job.d) (t := Job.t) (N := Job.N) raw).1
  exact (hf.mul hn).put.append raw

theorem first_cap (k : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ d N (t : TopQuestion d) (s : State),
      t.measure ≤ N → s.reg 26 = Codec.nat.put d → Clean k s →
      RunsTo p (s.set 0 (project N t)) (s.set 0 (rawCap ⟨d,N,t⟩)) (A * (N+2+d)^b) := by
  let reg := fun i : Bool => if i then 26 else 0
  obtain ⟨p, _, ⟨A, b, price⟩, run⟩ := raw_cap_word.assign reg (dst := 0) (base := 33+k)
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
    (fun i hi => (s.set_other (by omega : i ≠ 0) _).trans (hs i (.inr hi)))
  rw [State.set_set] at r
  refine r.mono ((price _).trans ?_)
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

def finishCap := Level.compile scale_cap_word

theorem pay_cap (k : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ d N (t : TopQuestion d) (s : State),
      t.measure ≤ N → s.reg 26 = Codec.nat.put d → Clean k s →
      RunsTo p (s.set 0 (project N t)) (s.set 0 (capped N t))
        (A * (reserve d N+2+d)^b) := by
  obtain ⟨p,A,b,run⟩ := first_cap k
  let l := max b (max 2 finishCap.b)
  refine ⟨.seq p (.seq Cap.power (finishCap.code (k+3))), (34+A+finishCap.A)*4^l, l, ?_⟩
  intro d N t s h hd hs
  let v := reserve d N+2+d
  let u := 4*v
  have hu : 0 < u := by unfold u v; omega
  have hn : N ≤ reserve d N := Nat.le_mul_of_pos_left _ (work_pos d)
  have hp : 0 < N := (by decide : 0 < 16).trans_le (t.min_measure.trans h)
  have hf : (workScale d) ≤ reserve d N := Nat.le_mul_of_pos_right _ hp
  have a := (run d N t s h hd hs).mono
    (Cap.scale (show N+2+d ≤ u by unfold u v; omega) hu (show b ≤ l from le_max_left _ _))
  have y := (Cap.power_run d (project N t) (s.set 0 (rawCap ⟨d,N,t⟩))
    (State.set_here ..) (hs 2 (.inl (by decide))) (hs 3 (.inl (by decide)))
    (hs 4 (.inl (by decide)))).mono
    (Cap.scale (show (workScale d)+1 ≤ u by unfold u v; omega) hu
      (show 2 ≤ l by unfold l; omega))
  have hh : high (k+3) (s.set 0 (scaleCap ⟨d,N,t⟩)) := fun i hi =>
    (s.set_other (by omega : i ≠ 0) _).trans (hs i (.inr (by omega)))
  have z := (finishCap.run (k+3) ⟨d,N,t⟩ _ hh (State.set_here ..)).mono
    (Cap.scale (show (scaleCap ⟨d,N,t⟩).length+1 ≤ u by
      have := project_size t h
      simp only [scaleCap, List.length_append, Codec.nat_length]
      unfold u v
      omega) hu (show finishCap.b ≤ l by unfold l; omega))
  rw [State.set_set] at y z
  refine (a.seq (y.seq z)).mono ?_
  change _ ≤ (34+A+finishCap.A)*4^l*v^l
  rw [Nat.mul_assoc, ← Nat.mul_pow, show 4*v = u from rfl, Nat.add_mul, Nat.add_mul]
  have hv : 0 < u^l := Nat.pow_pos hu
  omega

end GI.RAM.QuarticProjection.SingleExponential
