module

public import GIReduce.Bound.Ordinary.Canonical.Solver
public import GIReduce.Bound.Ordinary.Exact.Structural

@[expose] public section

/-!
# Structural continuation only on finitely registered inputs

The kernel, top and coordinate images remain the same. The linear
failure therefore carries over. Perform the matching survey on
the new frame, so no hypothesis about invariance of the survey
under changes of lift representatives enters the continuation.
-/

namespace GI.Faithful.Ordinary.Exact

open GI.Bound GI.Simple GI.Tables GI.Faithful.Ordinary.Matching

structure Registered (c : Rules) (d : ℕ) (hd : 5 ≤ d) {a : ℕ} (ord : ExceptionalOrder.{0} d a) where
  expand (j : Internal d) (F : Frame j) (R : F.Register) :
    (∀ i k, F.lift i k = R.lift i k) → F.Exact → Blocked F hd c ord → Layers.Dialogue F c j.Reply

namespace Registered

variable {d a b : ℕ} {hd : 5 ≤ d} {c : Rules} {ord : ExceptionalOrder.{0} d a}
    (A : Registered c d hd ord)

def Correct : Prop :=
  ∀ (j : Internal d) (F : Frame j) (R : F.Register) (hr : ∀ i k, F.lift i k = R.lift i k)
    (hex : F.Exact) (h : Blocked F hd c ord) (f : ∀ z : F.Request c, z.val.Reply),
    (∀ z ∈ (A.expand j F R hr hex h).requests f, z.val.Good (f z)) →
      j.Good ((A.expand j F R hr hex h).run f)

def Priced : Prop :=
  ∀ (j : Internal d) (F : Frame j) (R : F.Register) (hr : ∀ i k, F.lift i k = R.lift i k)
    (hex : F.Exact) (h : Blocked F hd c ord) (f : ∀ z : F.Request c, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F R hr hex h)
      (c.prices.limits (Scales.mk d) j.measure)

variable {r : Rates} {q : Rules} {e : ℕ} (s : Matching.Residual.Upgrade c q r a b e d)

def run (j : Internal d) (F : Frame j) (R : F.Register)
    (hr : ∀ i k, F.lift i k = R.lift i k) (hex : F.Exact) (h : F.Hard hd q) :
    Layers.Dialogue F q j.Reply :=
  .charge (survey e (start F hd c ord)) <|
    if he : Fits F hd c ord then perform (s.use j) e he
    else Query.reindex (s.rename j F) (A.expand j F R hr hex (blocked (s.restrict h) he))

def compile : Exact.Residual q d hd where
  expand j F hex h := Query.reindex (F.register.rename q)
    (A.run s j F.normalized F.register.installed (fun _ _ => rfl)
      (F.normalized_exact.mpr hex) ⟨h.blocked,h.tooLarge⟩)

end Registered
end GI.Faithful.Ordinary.Exact
