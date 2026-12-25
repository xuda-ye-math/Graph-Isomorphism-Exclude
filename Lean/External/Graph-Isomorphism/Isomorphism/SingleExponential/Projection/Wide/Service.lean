module

public import Isomorphism.SingleExponential.Projection.Walk.Program
public import Isomorphism.First.Quartic.Projection.Wide.Plain

@[expose] public section

/-!
# Saving the original packet during the ordinary call

The leading reserve changes from `W * N` to `W * N ^ 13`. We
compute the latter from the former and the visible bound `N`.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Sweep

open GI.Faithful Formula ShortRead.Second
open GI.SingleExponential.Inflation (reserve capacity ordinary complete)
open GI.SingleExponential (work_pos)
open GI.RAM.QuarticProjection.Wide (plain_project)

structure ProgramOnSaved (main : GI.CFSG.Factors) (k i e : ℕ)
    (A : ∀ d, Inflated.AffineSolver d i) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : SmallIndex i N t)
    (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    let z := complete main hd h (A d) e
    RunsTo code (s.set 0 (capped N t)) (s.set 0 (answer t z.1))
      (C * (reserve d N+2+d+z.2)^b)

def input : Context Job := ⟨Unit, fun _ x => capped x.N x.t⟩

theorem size {d N : ℕ} (t : TopQuestion d) (h : t.measure ≤ N) :
    (capped N t).length ≤ 3*reserve d N+2+d := by
  rw [capped, List.length_append, Codec.nat_length]
  have hp : N ≤ reserve d N := Nat.le_mul_of_pos_left _ (work_pos d)
  have hl := project_size t h
  omega

theorem write {out : Job → Bits} (k : ℕ) (w : Word input out) :
    ∃ (p : Program) (A b : ℕ), ∀ d N (t : TopQuestion d) (s : State),
      t.measure ≤ N → Clean k s →
      RunsTo p (s.set 0 (capped N t)) (s.set 0 (out ⟨d,N,t⟩)) (A*(reserve d N+2+d)^b) := by
  obtain ⟨p, _, ⟨A,b,price⟩, run⟩ := w.assign (fun _ => 0) (dst := 0) (base := 33+k)
    (by intros; omega) (by omega)
  refine ⟨p,A*3^b,b,?_⟩
  intro d N t s ht hc
  have hl := size t ht
  have r := run (s.set 0 (capped N t)) ⟨d,N,t⟩ (3*reserve d N+2+d)
    (fun _ => State.set_here ..) (fun _ => hl) (by rw [State.set_here]; exact hl)
    (fun i hi => (s.set_other (by omega : i ≠ 0) _).trans (hc i (.inr hi)))
  rw [State.set_set] at r
  refine r.mono ((price _).trans ?_)
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

def plain (x : Job) := capped (x.N^13) x.t.plain

theorem plain_word : Word input plain := by
  obtain ⟨hc,hp⟩ := parse_capped (d := Job.d) (N := Job.N) (t := Job.t) (Word.input input ())
  have hn := (parse_project (d := Job.d) (N := Job.N) (t := Job.t) hp).1
  have a : Num input (fun x => reserve x.d (x.N^13)) := by
    apply (hc.mul (First.Cap.fixed_power hn 12)).congr
    intro x
    rw [reserve,reserve,Nat.mul_assoc,show (13 : ℕ) = 1+12 from rfl,Nat.pow_add,Nat.pow_one]
  exact a.put.append (plain_project (d := Job.d) (N := Job.N) (t := Job.t) hp)

end GI.RAM.QuarticProjection.SingleExponential.Sweep
