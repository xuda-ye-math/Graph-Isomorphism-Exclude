module

public import GIReduce.Bound.Ordinary.Diagonal.Price

@[expose] public section

/-!
# The shifted diagonal service on detected kernel classes

The external assumptions concern the input dimensions, class
bounds, and table reduction. A positive finite test supplies the
linkage. Correctness gives the entire inverse image in the cover,
including elements acting trivially on both sides.
-/

namespace GI.Faithful.Linked.Paired

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (x : Paired d m s k n G Q)
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

structure Limits (F : Frame j) (c : Rules) (r : Tables.Rates) (p : Monomial) (a : ℕ) : Prop where
  support : Matching.Support c r p j
  more : Matching.Support c r (Input.cube p) j
  further : Matching.Support c r (Input.cube (Input.cube p)) j
  width : x.width ≤ p.eval (Scales.mk d).P j.measure
  bounded : ∀ e, GammaHat d (x.B.side e).toPerm.range
  rows : ∀ i, Nat.card (x.B.fiber i) ≤ a
  room : Nat.clog 2 (Nat.card Q) + a * Nat.clog 2 (n*n) + a * Nat.clog 2 (n*n) ≤
    F.scale * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)
  small : F.topLog = 0 → Nat.clog 2 (Nat.card Q) + a * Nat.clog 2 (n*n) + a * Nat.clog 2 (n*n) ≤
    (d+2+Nat.clog 2 j.measure)^c.index

variable (T : Tables.Reduction r d) (H : x.Limits F c r p a)
    (h : x.test = true) (u v : Perm n)

include H h in
theorem routed : (x.diagonal u v).Routed x.parts F c r p a := by
  have le := (Nat.le_add_right (Nat.clog 2 (Nat.card Q)) (a * Nat.clog 2 (n*n))).trans
    (Nat.le_add_right _ (a * Nat.clog 2 (n*n)))
  exact ⟨⟨H.support,H.width,le.trans H.room,fun hz => le.trans (H.small hz)⟩,
    x.parts_width,x.linked h,x.B.square_class H.bounded,x.B.square_controlled H.rows,
    H.more,H.further,H.room,H.small⟩

variable [DecidableEq G] (f : ∀ y : F.Request c, y.val.Reply)

def solve : Query (fun y : F.Request c => y.val.Reply) (Answer G) :=
  .charge (x.testFee r.operation)
    ((x.diagonal u v).linked x.parts T (x.routed H h u v))

theorem short : Tables.Compact m ((x.solve T H h u v).run f) :=
  Input.linked_short _ _ _ _ _

theorem exact_answer (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (x.solve T H h u v).requests f, y.val.Good (f y)) :
    values ((x.solve T H h u v).run f) = x.B.equalizer u v :=
  (Input.linked_exact _ _ T (x.routed H h u v) f ht hp hf).trans (x.B.equalizer_exact u v)

def work (r : Tables.Rates) (p : Monomial) := (testPower r.operation p).plus (Input.linkedWork r p)

theorem priced (hd : 5 ≤ d) (hp : T.Priced) :
    (x.solve T H h u v).localCost f ≤ (work r p).eval (Scales.mk d).F j.measure ∧
    ((x.solve T H h u v).requests f).length ≤
      (Input.linkedCalls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := Input.linked_priced _ _ T (x.routed H h u v) f hd hp
  exact ⟨(Nat.add_le_add (x.test_price r.operation hd H.width) hw).trans
    (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)),hc⟩

end GI.Faithful.Linked.Paired
