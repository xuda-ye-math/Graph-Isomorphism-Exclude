module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Turns

@[expose] public section

/-!
# Paired routing with a small descendant top

The same marked construction works at every top. The condition on
the initial frame occurs only in the budget for the inherited top,
and the ordinary work and request polynomials are unchanged.
-/

namespace GI.Faithful.Linked.Paired

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (x : Paired d m s k n G Q)

open GI.Bound GI.Faithful.Ordinary

theorem focusPad : 2*k*(k+1) ≤ x.width^3 := by
  have hk := x.dimensions.2.2.1
  have h : 2*k ≤ x.width^2 :=
    Tables.Size.mul (Tables.Size.one x.minWidth) (Tables.Size.one (le_of_lt hk))
  exact Tables.Size.mul h (Tables.Size.one hk)

variable {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

theorem focusAccess (H : x.FocusOptions F c r p a) (u v : Perm n) :
    Input.CompactRows.Access (x.diagonal u v) (2*k) F c r p a := by
  have ht := (Nat.le_add_right (Nat.clog 2 (Nat.card Q)) (a * Nat.clog 2 (n*n))).trans
    ((Nat.le_add_right _ _).trans H.room)
  exact ⟨⟨H.support,H.width,ht,H.small⟩,
    x.parts_width,x.B.square_class (x.focusBoundedSide H),H.localMore,H.localFurther⟩

variable [DecidableEq G] (T : Tables.Reduction r d) (H : x.FocusOptions F c r p a)
    (h : x.test = true) (u v : Perm n)

def focusChoose : (x.diagonal u v).Turns x.parts F c T p :=
  (x.movingRows u v H.classBound H.rows).turns x.parts T
    (x.focusAccess H u v) x.focusPad (x.B.linkage _ (x.test_iff.mp h))

def focusDispatch : Query (fun y : F.Request c => y.val.Reply) (Answer G) :=
  .charge (x.testFee r.operation) (x.focusChoose T H h u v).solve

variable (f : ∀ y : F.Request c, y.val.Reply)

theorem focusDispatch_short : Tables.Compact m ((x.focusDispatch T H h u v).run f) :=
  (x.focusChoose T H h u v).solve_short f

theorem focusDispatch_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (x.focusDispatch T H h u v).requests f, y.val.Good (f y)) :
    values ((x.focusDispatch T H h u v).run f) = x.B.equalizer u v :=
  ((x.focusChoose T H h u v).solve_exact f ht hp hf).trans (x.B.equalizer_exact u v)

theorem focusDispatch_priced (hd : 5 ≤ d) (hp : T.Priced) :
    (x.focusDispatch T H h u v).localCost f ≤ (work r p).eval (Scales.mk d).F j.measure ∧
    ((x.focusDispatch T H h u v).requests f).length ≤
      (Input.linkedCalls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := (x.focusChoose T H h u v).solve_priced f hd hp
  exact ⟨(Nat.add_le_add (x.test_price r.operation hd H.width) hw).trans
    (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)),hc⟩

end GI.Faithful.Linked.Paired
