module

public import GIMachine.Auxiliary.SingleExponential.Components.Restrict
public import GIReduce.Auxiliary.SingleExponential.Components.Nonfull
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-!
# Input to the comparison of two semisimple systems

The ambient algebra and the charged subspace have independent bases.
Each center projection uses these same ambient coordinates. A failed
orbit can only involve positive-dimensional rectangles.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

structure Comparison (p : ℕ) [Fact p.Prime] (G X W : Type) [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] where
  D : Tables.Subset.Domain X
  π : G →* Equiv.Perm X
  inj : Function.Injective π
  gens : List G
  top : listGroup gens = ⊤
  P : Family (ZMod p) G W
  R : Family (ZMod p) G W
  [first : IsSemisimpleRing P.coeff]
  [second : IsSemisimpleRing R.coeff]
  V : Submodule (ZMod p) W
  invariant : Invariant P R V
  x : V
  y : V
  ambient : IndexedBasis (ZMod p) W
  vBasis : IndexedBasis (ZMod p) V
  aBasis : IndexedBasis (ZMod p) P.coeff
  bBasis : IndexedBasis (ZMod p) R.coeff

namespace Comparison

attribute [instance] first second

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X]
    [DecidableEq X] [Ring W] [Algebra (ZMod p) W] (q : Comparison p G X W)

abbrev goal := solutions q.P q.R q.x.val q.y.val
abbrev dimension := q.vBasis.1
abbrev Address := GI.Auxiliary.SingleExponential.Components.Address q.P q.R

theorem rank : finrank (ZMod p) q.V = q.dimension :=
  (finrank_eq_card_basis q.vBasis.2).trans (Fintype.card_fin _)

theorem width : finrank (ZMod p) W = q.ambient.1 :=
  (finrank_eq_card_basis q.ambient.2).trans (Fintype.card_fin _)

def rightSpace (z : q.Address) := columns q.P z.2
def leftSpace (z : q.Address) := rows q.R z.1
def space (z : q.Address) := piece q.P q.R q.V z

def ub (z : q.Address) := standardBasis q.ambient.2 (q.rightSpace z)
def lb (z : q.Address) := standardBasis q.ambient.2 (q.leftSpace z)
def vb (z : q.Address) := standardBasis q.ambient.2 (q.space z)

theorem vb_size (z : q.Address) : (q.vb z).1 = finrank (ZMod p) (q.space z) :=
  ((finrank_eq_card_basis (q.vb z).2).trans (Fintype.card_fin _)).symm

variable [Finite W] [DecidableEq W]

abbrev Orbit := GI.Auxiliary.SingleExponential.Components.Orbit q.P q.R

variable (o : q.Orbit)

def Failed := o.joint q.x.val q.y.val ≠ Set.univ

theorem positive (hf : q.Failed o) (i : o.Index) : 0 < (q.vb (o.addr i)).1 := by
  let := Module.Finite.of_basis q.ambient.2
  rw [q.vb_size]
  exact Nat.pos_of_ne_zero fun hz =>
    hf (o.zero_full q.invariant (i := i) hz q.x.property q.y.property)

theorem bound (i : o.Index) :
    o.count * (q.vb (o.addr i)).1 ≤ q.dimension := by
  let := Module.Finite.of_basis q.ambient.2
  rw [q.vb_size,← q.rank]
  exact o.rank q.invariant i

theorem cost (i : o.Index) {m : ℕ} (hm : q.dimension ≤ m) :
    o.count * (q.vb (o.addr i)).1 ^ 2 ≤ m^2 :=
  orbit_square ((q.bound o i).trans hm)

theorem nonempty (hf : q.Failed o) : 0 < o.count := by
  apply Nat.pos_of_ne_zero
  intro h
  exact hf (Set.eq_univ_of_forall fun _ i => False.elim
    (Nat.not_lt_zero _ (i.isLt.trans_eq h)))

end Comparison

namespace Pending

theorem layer_room {n a b m : ℕ} (h : n ≤ (a+b)^2) (ha : a < m)
    (hb : b ≤ a*(m-1)) : n ≤ m^4 := by
  have ha' : a+b ≤ m^2 := by
    calc
      _ ≤ a + a*(m-1) := Nat.add_le_add_left hb a
      _ = a * m := by rw [Nat.add_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
      _ ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ ha.le
  exact (h.trans (Nat.pow_le_pow_left ha' 2)).trans_eq (pow_mul _ 2 2).symm

end Pending
end GI.RAM.Auxiliary.SingleExponential.Components
