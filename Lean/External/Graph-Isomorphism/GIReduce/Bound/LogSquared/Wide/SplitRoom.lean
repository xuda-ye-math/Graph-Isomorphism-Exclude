module

public import GIReduce.Bound.LogSquared.Wide.SplitBase

@[expose] public section

/-!
# Capacity of a split presentation

The packet bound uses both projections but does not require any
order estimate on their product.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Tables GI.Faithful.Ordinary.Table.Local
namespace SplitFrame
variable {G : Type} [Group G] {s t n : ℕ} {R : Numbered d s G} (S : Split R)

structure Fits (F : Frame j) (c : Rules) (w u N t : ℕ) : Prop where
  limit : t ≤ width d w
  min : 16 ≤ N
  degree : s+1 ≤ N
  rows : t+1 ≤ N
  generators : R.gens.length ≤ N
  bits : N^42 ≤ c.prices.bits.eval (scale d) j.measure
  top : Nat.clog 2 (Nat.card S.top.range) ≤ F.scale*c.ambient.eval (d+2) (Nat.clog 2 j.measure+1)
  localSize : S.t+1 ≤ (F.maxLog+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1)
  index : F.topLog = 0 → Nat.clog 2 (Nat.card S.top.range) ≤ (d+2+Nat.clog 2 j.measure)^c.index
  cap : Gate.Cap j N u

variable {S}
theorem room (h : Fits S F c w u N t) : Room F c w (base S w) N t where
  limit := h.limit
  min := h.min
  topDegree := (Nat.succ_le_succ S.top_le).trans h.degree
  localDegree := (Nat.succ_le_succ S.local_le).trans h.degree
  rows := h.rows
  generators := (List.length_map ..).le.trans (S.head_length.le.trans h.generators)
  relations := Nat.zero_le _
  cyclic := Nat.zero_le _
  other := (List.length_map ..).le.trans h.generators
  bits := h.bits
  top := (congrArg (Nat.clog 2) (Ordinary.Table.order S.head)).le.trans h.top
  degree := h.localSize
  index ht := (index S w).le.trans (h.index ht)

def port (h : Fits S F c w u N t) :
    Star.Port (channel F c w N) t (MonoidHom.id G) :=
  (room h).port R.classBound

end SplitFrame
end GI.LogSquared.Wide
end
