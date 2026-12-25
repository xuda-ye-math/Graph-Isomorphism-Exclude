module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Independent
public import GIReduce.Bound.Ordinary.Enlarge.Small.Walk.Finish

@[expose] public section

/-!
# Local turns for the S1 propagation algorithm

The global table still uses its actual top. Only the marked
stage and its entry problems need the all-local route. The same
bounds apply to any screened sequence of intermediate cosets.
-/

namespace GI.Faithful.Linked.Input.CompactRows

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q : Type} [Group G] [Group Q] {d m s k n a l : ℕ} {t : Input d m s k n G Q}
    (C : t.CompactRows a)

open GI.Bound

variable {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}
    (A : Parts t.S.rows (Fin l))

structure Access (t : Input d m s k n G Q) (l : ℕ) (F : Frame j) (c : Rules)
    (r : Tables.Rates) (p : Monomial) (a : ℕ) : Prop extends t.Limits F c r p where
  parts : l+1 ≤ t.width^3
  bounded : GammaHat d t.S.points.toPerm.range
  more : Focus.Support F c r (cube p) a
  further : Focus.Support F c r (cube (cube p)) a

variable (T : Tables.Reduction r d) (H : Access t l F c r p a)
    (L : Linkage (S := t.S) A t.source)

theorem ready (i : Fin k) (u : ℕ) (b : Fin n → Bool) (z : GeneratorCoset (t.S.isotropy i))
    (h : t.screen A i u z = true) :
    Focus.Ready (t.stageProblem A i u b z H.bounded) F c r (cube p) a := by
  refine ⟨?_,H.more,H.further⟩
  rw [cube,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (t.stage_width A i u b z _ H.parts ((t.screen_iff A i u z).mp h).1).trans
    (Nat.pow_le_pow_left H.width _)

def turns [DecidableEq G] : t.Turns A F c T p where
  toLimits := H.toLimits
  bounded := H.bounded
  linked := ⟨L⟩
  run i u b z h :=
    (C.focus A i u z b H.bounded L h).solve T (ready A H i u b z h)
  short i u b z h f :=
    (C.focus A i u z b H.bounded L h).short T (ready A H i u b z h) f
  exact i u b z h f ht hp hv hf :=
    (C.focus A i u z b H.bounded L h).correct T (ready A H i u b z h) f ht hp
      (L.independent (A.reached _ _ _ _ _ hv)) hf
  priced i u b z h f hd hp :=
    (C.focus A i u z b H.bounded L h).priced T (ready A H i u b z h) f hd hp

end GI.Faithful.Linked.Input.CompactRows
