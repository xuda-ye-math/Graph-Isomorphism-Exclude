module

public import Isomorphism.First.Quartic.Projection.Dispatch
public import GIReduce.Bound.Small.Unlisted

@[expose] public section

/-!
# Saved projection input after both bounded searches

The exact search cap is available as a leading field. The original
bound and the packet follow it unchanged. The remaining procedure
is called only when neither search supplied a coset answer.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula ShortRead.Second

def capped {d : ℕ} (N : ℕ) (t : TopQuestion d) :=
  Codec.nat.put (projectedCap d N) ++ project N t

theorem parse_capped {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    (h : Word Γ (fun a => capped (N a) (t a))) :
    Num Γ (fun a => projectedCap (d a) (N a)) ∧ Word Γ (fun a => project (N a) (t a)) :=
  ⟨h.headField.congr fun _ => field_zero _ _,
    (h.afterFields (Num.const _ 1)).congr fun _ => First.Restrict.after_one _ _⟩

structure UnlistedProgram (k : ℕ) {i : ℕ} (U : ∀ d, 5 ≤ d → Unlisted d i) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : BeyondLayers i N t)
    (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    let z := (U d hd).run N t h
    RunsTo code (s.set 0 (capped N t)) (s.set 0 (answer t z.1))
      (A * (projectedCap d N+2+d+z.2)^b)

end GI.RAM.QuarticProjection
