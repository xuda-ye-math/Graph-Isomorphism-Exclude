module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformSide

@[expose] public section

/-!
# Matrix words for the cell and its blocks
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

attribute [local irreducible] vertexNum pairDeck pairAt standardBasis

namespace Row

variable (r : Row)

abbrev Op := SideAlg (ZMod r.a.p) r.q.P r.q.R r.v
abbrev side := sideMatrixEquiv r.q.P r.q.R r.base.2

def block : Basis (Fin (r.base.1 * r.base.1)) (ZMod r.a.p) r.Op :=
  (Pi.basisFun (ZMod r.a.p) (Fin (r.base.1 * r.base.1))).map
    (r.side.toLinearEquiv.trans (matrixCoordsEquiv r.base.1)).symm

theorem block_repr (T : r.Op) (k : Fin (r.base.1 * r.base.1)) :
    r.block.repr T k = r.side T k.divNat k.modNat := by
  simp only [block, Basis.map_repr]
  rfl

attribute [local irreducible] block

abbrev width := (1 + r.count) * r.base.1
abbrev ambient := cellAmbientBasis r.cell r.options r.base.2
abbrev square := cellMatrixEquiv r.cell r.options r.base.2

end Row

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

namespace Seen

variable (h : Seen Γ r)
include h

theorem block : Nonunit.Visible Γ (fun i => (r i).block) :=
  Square.visible (n := fun i => (r i).base.1) (A := fun i => (r i).Op)
    (fun i => (r i).block) (fun i => (r i).side)
    (fun i => (r i).block_repr) h.given.algebra.prime h.size

theorem width : Num Γ (fun i => (r i).width) :=
  ((Num.const _ 1).add h.count).mul h.size

theorem ambient : Nonunit.Visible Γ (fun i => (r i).ambient) :=
  Square.visible (n := fun i => (r i).width) (A := fun i => (r i).cell.Alg)
    (fun i => (r i).ambient) (fun i => (r i).square)
    (fun i => cellAmbientBasis_repr (r i).cell (r i).options (r i).base.2) h.given.algebra.prime h.width

theorem represented (T : ∀ i, (r i).Op) (w : ∀ i, (r i).a.W)
    (e : ∀ i, Represents (r i).q.P (r i).q.R (r i).v (T i) (w i))
    (hw : Word Γ (fun i => vector (r i).q.ambient.2 (w i))) :
    Word Γ (fun i => vector (r i).block (T i)) := by
  let n := fun i => (r i).base.1 * (r i).base.1
  let k := fun z : Σ i, Fin (n i) => z.2
  have hxy := View.split (m := fun z : Σ i, Fin (n i) => (r z.1).base.1)
    (n := fun z => (r z.1).base.1) k (h.size.liftFin n) (Num.finIndex Γ n)
  refine pack_residues (fun i => (r i).block) T (h.size.mul h.size) ?_
  exact ((h.liftFin n).entry (fun z => T z.1) (fun z => w z.1) (fun z => e z.1)
    (hw.liftFin n) (fun z => (k z).divNat) (fun z => (k z).modNat) hxy.1 hxy.2).congr
    fun z => ((r z.1).block_repr _ _).symm

theorem liftBlock (k : ∀ i, (r i).K)
    (hk : Scan.Table Γ (fun i => (r i).q.u (k i).val)) :
    Word Γ (fun i => vector (r i).block
      (sideLift (r i).q.P (r i).q.R (r i).v ((r i).cell.kv_side (k i))).val) :=
  h.represented _ _ (fun i => represents_lift _ _ _ ((r i).cell.kv_side (k i)))
    (vertexLiftWord h.given (fun i => (r i).v) h.side (fun i => (k i).val) hk)

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
