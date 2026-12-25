module

public import Isomorphism.First.Quartic.Projection.Cyclic.Service
public import Isomorphism.First.Quartic.Projection.Wide.Service

@[expose] public section

/-!
# Compiling the comparison loop into the cyclic projection program

A job reaching this arm already satisfies the power index test. The
compiled formula reads only the packet with its unary search cap. It
uses scratch registers above the caller's saved state.
-/

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful Formula ShortRead.Second

abbrev Request := {x : Job // FitsPowers x.N x.t}

def ports : Context Request := Wide.input.reindex Subtype.val

def output (x : Request) := answer x.val.t x.val.t.byPowers

theorem compile (k : ℕ) (w : Word ports output) :
    ∃ (p : Program) (A b : ℕ), ∀ d N (t : TopQuestion d),
      FitsPowers N t → ∀ s, Clean k s →
      RunsTo p (s.set 0 (capped N t)) (s.set 0 (answer t t.byPowers))
        (A*(projectedCap d N+2+d)^b) := by
  obtain ⟨p, _, ⟨A,b,price⟩, run⟩ := w.assign (fun _ => 0) (dst := 0) (base := 33+k)
    (by intros; omega) (by omega)
  refine ⟨p,A*3^b,b,?_⟩
  intro d N t h s hc
  let x : Request := ⟨⟨d,N,t⟩,h⟩
  have hl := Wide.size t h.1
  have r := run (s.set 0 (capped N t)) x (3*projectedCap d N+2+d)
    (fun _ => State.set_here ..) (fun _ => hl) (by rw [State.set_here]; exact hl)
    (fun i hi => (s.set_other (by omega : i ≠ 0) _).trans (hc i (.inr hi)))
  rw [State.set_set] at r
  refine r.mono ((price _).trans ?_)
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem assemble (k e : ℕ) (w : Word ports output) : Nonempty (PowersProgram k e) := by
  obtain ⟨p,A,b,run⟩ := compile k w
  refine ⟨⟨p,A,b,?_⟩⟩
  intro d _ N t h s _ hc
  exact (run d N t h s hc).mono (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))

end GI.RAM.QuarticProjection.Cyclic
