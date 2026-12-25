module

public import GIReduce.Bound.LogSquared.Wide.Header
public import GIReduce.Bound.LogSquared.Wide.Rules

@[expose] public section

/-!
# Frame bounds independent of all table entries

At most t rows can be reached in a layer. The packet size and
degree bounds are checked once, before any matching choices.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
variable {j : Internal d} {F : Frame j} {c : Rules} {w N t : ℕ}
    {C : Base d (width d w) μ}

structure Room (F : Frame j) (c : Rules) (w : ℕ)
    (C : Base d (width d w) μ) (N t : ℕ) : Prop where
  limit : t ≤ width d w
  min : 16 ≤ N
  topDegree : C.J.degree+1 ≤ N
  localDegree : C.B.degree+1 ≤ N
  rows : t+1 ≤ N
  generators : C.J.cover.generators.length ≤ N
  relations : C.J.cover.relations.length ≤ N
  cyclic : C.J.cyclicLifts.length ≤ N
  other : C.B.gens.length ≤ N
  bits : N^42 ≤ c.prices.bits.eval (scale d) j.measure
  top : Nat.clog 2 (Nat.card C.J.cover.denote) ≤
    F.scale*c.ambient.eval (d+2) (Nat.clog 2 j.measure+1)
  degree : C.B.degree+1 ≤ (F.maxLog+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1)
  index : F.topLog = 0 → C.J.logIndex ≤ (d+2+Nat.clog 2 j.measure)^c.index

namespace Room
variable (h : Room F c w C N t)
    (a b : GeneratorCoset (Wreath G (Fin q))) (hp : 1 ≤ q) (hq : q ≤ t)
    {W : Subgroup (Equiv.Perm (Fin q))} (hw : GammaHat d W)
    (ha : Star.Inside W a) (hb : Star.Inside W b)

theorem header : Header (C.ticket a b hp (hq.trans h.limit)) N :=
  ⟨h.min,h.topDegree,h.localDegree,(Nat.succ_le_succ hq).trans h.rows,
    h.generators,h.relations,h.cyclic,h.other⟩

def submit : Packet F c w :=
  ⟨C.acquire a b hp (hq.trans h.limit),
    pack_admissible _ (C.admissible a b hp _ W hw ha hb),
    (packed_measure _ (h.header a b hp hq)).trans h.bits,h.top,h.degree,h.index⟩

theorem grade : (h.submit a b hp hq hw ha hb).val.sourceDegree ≤ N^3 :=
  degree_le (C.ticket a b hp (hq.trans h.limit)) (h.header a b hp hq)

end Room
end GI.LogSquared.Wide
