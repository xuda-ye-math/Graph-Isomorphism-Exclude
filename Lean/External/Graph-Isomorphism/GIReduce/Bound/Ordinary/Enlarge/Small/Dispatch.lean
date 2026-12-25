module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Choice

@[expose] public section

/-!
# Complete paired routing in either initial-top case

The two routes share the S1 root walk. One uses ordinary tables,
the other sends the marked root and its two-row comparisons
through the local factor. Both obey the same cost bound.
-/

namespace GI.Faithful.Linked.Paired

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (x : Paired d m s k n G Q)

open GI.Bound GI.Faithful.Ordinary

variable [DecidableEq G] {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates}
    {p : Monomial} (T : Tables.Reduction r d) (H : x.Options F c r p a)
    (h : x.test = true) (u v : Perm n)

def choose : (x.diagonal u v).Turns x.parts F c T p :=
  if hz : x.topTest = true then
    (x.compactRows (x.trivial hz) u v H.classBound H.rows).turns x.parts T
      (x.localAccess H u v) (x.B.linkage _ (x.test_iff.mp h))
  else
    (x.routed (x.ordinaryLimits H hz) h u v).turns T

def dispatch : Query (fun y : F.Request c => y.val.Reply) (Answer G) :=
  .charge (x.testFee r.operation) (x.choose T H h u v).solve

variable (f : ∀ y : F.Request c, y.val.Reply)

theorem dispatch_short : Tables.Compact m ((x.dispatch T H h u v).run f) :=
  (x.choose T H h u v).solve_short f

theorem dispatch_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (x.dispatch T H h u v).requests f, y.val.Good (f y)) :
    values ((x.dispatch T H h u v).run f) = x.B.equalizer u v :=
  ((x.choose T H h u v).solve_exact f ht hp hf).trans (x.B.equalizer_exact u v)

theorem dispatch_priced (hd : 5 ≤ d) (hp : T.Priced) :
    (x.dispatch T H h u v).localCost f ≤ (work r p).eval (Scales.mk d).F j.measure ∧
    ((x.dispatch T H h u v).requests f).length ≤
      (Input.linkedCalls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := (x.choose T H h u v).solve_priced f hd hp
  exact ⟨(Nat.add_le_add (x.test_price r.operation hd H.width) hw).trans
    (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)),hc⟩

end GI.Faithful.Linked.Paired
