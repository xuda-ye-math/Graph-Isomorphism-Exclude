module

public import GIReduce.Bound.Ordinary.Linked.Screen
public import GIReduce.Bound.Ordinary.Linked.Independent

@[expose] public section

/-!
# Size and class conditions for every round of a linked problem

The same allowance applies at every root and radius. Only the
original top order and two copies of a single row control bound
enter the order guard.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n l a : ℕ} (t : Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l)) {j : Internal d} {F : Frame j}
    {c : Rules} {r : Tables.Rates} {p : Monomial}

structure Routed (F : Frame j) (c : Rules) (r : Tables.Rates) (p : Monomial) (a : ℕ) :
    Prop extends t.Limits F c r p where
  parts : l+1 ≤ t.width^3
  linked : Nonempty (Linkage (S := t.S) A t.source)
  bounded : GammaHat d t.S.points.toPerm.range
  controlled : t.S.Controlled a
  more : Matching.Support c r (cube p) j
  further : Matching.Support c r (cube (cube p)) j
  room : Nat.clog 2 (Nat.card Q) + a * Nat.clog 2 n + a * Nat.clog 2 n ≤
    F.scale * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)
  small : F.topLog = 0 → Nat.clog 2 (Nat.card Q) + a * Nat.clog 2 n + a * Nat.clog 2 n ≤
    (d+2+Nat.clog 2 j.measure)^c.index

variable (R : t.Routed A F c r p a) (i : Fin k) (u : ℕ) (b : Fin n → Bool)
    (z : GeneratorCoset (t.S.isotropy i))

theorem stage_ready (h : t.screen A i u z = true) :
    (t.stageProblem A i u b z R.bounded).Ready F c r (cube p) := by
  let := Finite.of_injective _ t.numbered.injective
  let y := t.stageProblem A i u b z R.bounded
  obtain ⟨hz,hs⟩ := (t.screen_iff _ _ _ _).mp h
  obtain ⟨L⟩ := R.linked
  have ht : Nat.clog 2 (Nat.card (t.tagsAt i z)) ≤
      Nat.clog 2 (Nat.card Q) + a * Nat.clog 2 n + a * Nat.clog 2 n := by
    apply le_trans _ (Nat.le_add_right _ _)
    simpa only [Nat.card_fin] using R.controlled.root_log (t.groupAt i z)
  have hu (q : Fin l) : Nat.clog 2 (Nat.card (y.S.focused q).toPerm.range) ≤
      Nat.clog 2 (Nat.card Q) + a * Nat.clog 2 n + a * Nat.clog 2 n := by
    let _ : DecidablePred (· ∈ (A.stage t.S i u (t.groupAt i z)).fiber q) := y.decides q
    have he := L.stage_log hs R.controlled q
    rw [Nat.card_fin] at he
    exact he
  refine ⟨⟨R.more,?_,ht.trans R.room,fun he => ht.trans (R.small he)⟩,
    R.further,A.stage_class _ _ _ _ R.bounded,fun q => (hu q).trans R.room,
    fun he q => (hu q).trans (R.small he)⟩
  rw [cube,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (t.stage_width A i u b z _ R.parts hz).trans (Nat.pow_le_pow_left R.width _)

theorem stage_independent (h : z.solutions = A.rooted t.S i u t.source b) :
    (t.stageProblem A i u b z R.bounded).S.Independent := by
  obtain ⟨L⟩ := R.linked
  exact L.independent (A.reached _ _ _ _ _ h)

end GI.Faithful.Linked.Input
