module

public import GIReduce.LogSquared.Positions.BlockRestriction

@[expose] public section

/-!
# Computing all subgroup lists, quotient scans and scalar requests from fixed ambient data
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z) [Algebra k A] [IsScalarTower k A Z]

variable (x y : Z)
open GI.FiniteAlgebra.Transport

open Coupling FrameTree.Levels
variable [FiniteDimensional k Z]

variable [Finite G] {P : Type} [Fintype P] [DecidableEq P] [DecidableEq G]
    (N : Subgroup G) [N.Normal] (D : GI.Service.Domain G P)
    (xs : List G) (hx : listGroup xs = N)
    (s : List G) (hs : listGroup s = ⊤)
    {cap b : ℕ} (bound : Bounds N cap b)
    (a : ∀ t : U.Ticket x y, Required N D xs hx t.coset t.input cap)
    (meet : ∀ (t : U.Ticket x y) (q : Pair (Tail.group t.coset)), q.Reply)

include hs bound in
def build : U.Factory x y b where
  generators := D.reduce s
  generate := (D.reduce_eq s).trans hs
  short := by
    have he := compressWith_order D.member_iff s
    rw [listGroup_compressWith D.member_iff,hs] at he
    exact he.trans (Subgroup.card_le_card_group _)
  present t := install N D xs hx bound t.coset t.input (a t)
  intersect := meet

theorem live_lists (t : U.Ticket x y) :
    let z := (U.build x y N D xs hx s hs bound a meet).present t
    z.s.length ≤ cap ∧ z.kernel.length ≤ Fintype.card P ^ 2 :=
  enumeration N D xs hx bound t.coset t.input (a t)

variable [Module.Finite k A] (f : ∀ q, (U.build x y N D xs hx s hs bound a meet).Answer q)

theorem built_price {m w : ℕ} (hm : finrank k Z ≤ m) (hb : b ≤ 2^w) :
    let r := U.build x y N D xs hx s hs bound a meet
    let ds := (r.solve.requests f).map r.dim
    squares ds ≤ 5*m^2*2^w ∧ ∀ n ∈ ds, n ≤ m :=
  (U.build x y N D xs hx s hs bound a meet).row_price f hm hb

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

