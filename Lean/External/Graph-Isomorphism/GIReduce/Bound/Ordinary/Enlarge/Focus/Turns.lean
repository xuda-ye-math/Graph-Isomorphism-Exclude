module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Solve

@[expose] public section

/-!
# Screened turns with a moving second label

The initial top survives into both split tables. Its conditional
index bound is inherited, while extra labels fit in the cubic stage
budget. Only correctly reached stages require independence.
-/

namespace GI.Faithful.Linked.Input.MovingRows

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n a l : ℕ} {t : Input d m s k n G Q}
    (C : t.MovingRows a) {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates}
    {p : Monomial} (A : Parts t.S.rows (Fin l))
    (T : Tables.Reduction r d) (H : CompactRows.Access t l F c r p a)
    (pad : l*(k+1) ≤ t.width^3) (L : Linkage (S := t.S) A t.source)

include pad in
theorem ready (i : Fin k) (u : ℕ) (b : Fin n → Bool) (z : GeneratorCoset (t.S.isotropy i))
    (h : t.screen A i u z = true) :
    Marked.Access (t.stageProblem A i u b z H.bounded) k F c r (cube p) a Q := by
  have hw : t.width^3 ≤ (cube p).eval (Scales.mk d).P j.measure := by
    rw [cube,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
    exact Nat.pow_le_pow_left H.width _
  refine ⟨⟨?_,H.more,H.further,H.top,H.index⟩,pad.trans hw⟩
  exact (t.stage_width A i u b z _ H.parts ((t.screen_iff A i u z).mp h).1).trans hw

def turns [DecidableEq G] : t.Turns A F c T p where
  toLimits := H.toLimits
  bounded := H.bounded
  linked := ⟨L⟩
  run i u b z h :=
    (C.marked A i u b z H.bounded L h).solve T (ready A H pad i u b z h)
  short i u b z h f :=
    (C.marked A i u b z H.bounded L h).short T (ready A H pad i u b z h) f
  exact i u b z h f ht hp hv hf :=
    (C.marked A i u b z H.bounded L h).correct T (ready A H pad i u b z h) f ht hp
      (L.independent (A.reached _ _ _ _ _ hv)) hf
  priced i u b z h f hd hp :=
    (C.marked A i u b z H.bounded L h).priced T (ready A H pad i u b z h) f hd hp

end GI.Faithful.Linked.Input.MovingRows
