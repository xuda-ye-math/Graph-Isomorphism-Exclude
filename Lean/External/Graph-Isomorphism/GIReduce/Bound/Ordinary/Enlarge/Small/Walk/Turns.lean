module

public import GIReduce.Bound.Ordinary.Linked.Routing

@[expose] public section

/-!
# Screened comparisons for a linked walk

A comparison may use a different presentation of the marked group.
It returns a coset in the current homogeneous subgroup. Its meaning
is required only at a correctly reached ball, whereas compactness
and both charges apply to every trace passing the screen.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ}
    (t : Input d m s k n G Q) (A : Parts t.S.rows (Fin l))
    {j : Internal d} {r : Tables.Rates}

structure Turns (F : Frame j) (c : Rules) (T : Tables.Reduction r d) (p : Monomial)
    extends t.Limits F c r p where
  bounded : GammaHat d t.S.points.toPerm.range
  linked : Nonempty (Linkage (S := t.S) A t.source)
  run : ∀ (i : Fin k) (u : ℕ) (_b : Fin n → Bool) (z : GeneratorCoset (t.S.isotropy i)),
    t.screen A i u z = true → Query (fun y : F.Request c => y.val.Reply) (Answer (t.groupAt i z))
  short : ∀ i u b z h (f : ∀ y : F.Request c, y.val.Reply),
    Tables.Compact m ((run i u b z h).run f)
  exact : ∀ i u b z h (f : ∀ y : F.Request c, y.val.Reply),
    T.Correct → T.Priced → z.solutions = A.rooted t.S i u t.source b →
    (∀ y ∈ (run i u b z h).requests f, y.val.Good (f y)) →
    values ((run i u b z h).run f) = (t.stageProblem A i u b z bounded).solutions
  priced : ∀ i u b z h (f : ∀ y : F.Request c, y.val.Reply), 5 ≤ d → T.Priced →
    (run i u b z h).localCost f ≤ (totalWork r (cube p)).eval (Scales.mk d).F j.measure ∧
    ((run i u b z h).requests f).length ≤
      (totalCalls r (cube p)).eval (Scales.mk d).P j.measure

variable {t A} {F : Frame j} {c : Rules} {p : Monomial} {a : ℕ}

/-- The original marked comparison realizes this interface under the usual order bounds. -/
def Routed.turns [DecidableEq G] (R : t.Routed A F c r p a) (T : Tables.Reduction r d) :
    t.Turns A F c T p where
  toLimits := R.toLimits
  bounded := R.bounded
  linked := R.linked
  run i u b z h :=
    (t.stageProblem A i u b z R.bounded).independent T (t.stage_ready A R i u b z h)
  short i u b z h f := independent_short _ _ (t.stage_ready A R i u b z h) f
  exact i u b z h f ht hp hv hf :=
    independent_correct _ _ (t.stage_ready A R i u b z h) f ht hp
      (t.stage_independent A R i u b z hv) hf
  priced i u b z h f hd hp := independent_priced _ _ (t.stage_ready A R i u b z h) f hd hp

end GI.Faithful.Linked.Input
