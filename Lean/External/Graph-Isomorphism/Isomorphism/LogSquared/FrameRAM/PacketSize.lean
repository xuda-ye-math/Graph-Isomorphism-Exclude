module

public import Isomorphism.LogSquared.FrameRAM.PacketBounds

@[expose] public section

/-! # A single polynomial for all positive inner calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Auxiliary.SingleExponential GI.Position.Batches
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic.Aligned.Common
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Packet
open BasisRAM
open Double
namespace Fits
variable {N : ℕ} {v : Node} (h : Fits N v) (z : 0 < v.v.d)
include h z

theorem fieldDegree : v.B.e ≤ N :=
  (Nat.le_mul_of_pos_right _ (fits_native v z)).trans (v.dimension.le.trans h.height)

omit z in
theorem ambient : v.B.n ≤ N :=
  (Nat.le_mul_of_pos_left _ (extension v)).trans (v.dimension.le.trans h.height)

set_option maxHeartbeats 410000 in
theorem stored : (word v).length ≤ N^32 := by
  have hN := h.floor
  have h4 (x : ℕ) (b : x ≤ N) := Tables.Size.up hN (Tables.Size.one b) (by decide : 1 ≤ 4)
  have cs := (width v).le.trans (h4 _ h.height)
  have mx (f : v.V → v.V) : (operation v.native f).length ≤ N^11 :=
    Size.matrix hN h.prime v.tape.tests cs (v.tape.gens.map f)
      (by rw [List.length_map,rows]; exact h4 _ h.height)
  have e := h.fieldDegree z
  have n := h.ambient
  have coeffs := Tables.Size.up hN (Tables.Size.mul h.coeff (Tables.Size.one e)) (by decide : 2+1 ≤ 4)
  have hn : (ones v.B.n).length ≤ N^1 := by simpa
  have he : (ones v.B.e).length ≤ N^1 := by simpa
  have spec := Size.joined hN (Size.joined hN he hn)
    (Size.joined hN (Size.vector hN h.prime _ cs v.left) (Size.vector hN h.prime _ cs v.right))
  have rings := Size.joined hN (Size.table hN h.prime v.B.field (h4 _ e))
    (Size.table hN h.prime v.scalarBasis coeffs)
  have ops := Size.sequence hN (basisAction v) h.coeff (fun i => mx (v.coefficient i))
  have lim := (seeds v).trans (Nat.pow_le_pow_left ((Nat.le_succ _).trans h.labels) 2)
  have ls := Tables.Size.list (Codec.permutation v.degree) (v.seeds.map v.act) hN
    ((List.length_map (f := v.act) (as := v.seeds)).le.trans lim) (by decide : 1 ≤ 2)
    (fun g _ => Tables.Size.permutation h.labels g)
  have rep := Size.sequence hN (lift v) lim (fun i => mx (v.operator (v.seeds.get i)))
  have size := Size.joined hN spec (Size.joined hN rings
    (Size.joined hN ops (Size.joined hN ls rep)))
  exact Tables.Size.up hN size (by decide : _ ≤ 32)
end Fits
end Packet

end Node

end GI.LogSquared.FrameRAM
end
