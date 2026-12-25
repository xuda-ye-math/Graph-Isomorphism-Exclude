module

public import Isomorphism.LogSquared.LightRAM.RowInduced

@[expose] public section

/-! # Lift an eligible generator with its normalized correcting unit -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

attribute [local instance] RowCut.subModule RowCut.subTower
attribute [local instance] RowCut.slotModule RowCut.slotTower

namespace RowCut

variable (b : RowCut)

abbrev motion (g : b.eligible) : RowEnd b.x.B.F b.U := (b.E.lift g).val

def Selected : Prop :=
  ∀ g : b.eligible, g ≠ 1 →
    b.x.N.D.primeCorrection b.x.B.e b.x.N.a b.x.N.b b.rs b.rs g.val = some (b.E.coeff g)

theorem perm_injective : Function.Injective b.perm :=
  (EqualizerRAM.ambient_faithful b.x.N.R b.x.B.v).comp b.eligible.subtype_injective

theorem one (g : b.eligible) : Scan.distance (b.perm g) 1 = 0 ↔ g = 1 := by
  rw [Scan.distance_eq,← map_one b.perm,b.perm_injective.eq_iff]

end RowCut

namespace View
variable {b : α → RowCut} (h : View aux Γ b)
include h

theorem identity (g : ∀ i, (b i).eligible)
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Num Γ (fun i => bit (g i = 1)) := by
  have hn := h.visible.total
  have p := bit_isZero (hg.distance_num (Scan.Table.identity hn) hn)
  exact p.congr fun i => congrArg bit (propext ((b i).one (g i)))

set_option maxHeartbeats 650000 in
theorem normalized (hs : ∀ i, (b i).Selected) (g : ∀ i, (b i).eligible)
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Word Γ (fun i => (b i).x.coeffRow (op ((b i).E.coeff (g i)).val)) := by
  apply cases_word (h.identity g hg)
  · apply (h.visible.primeAlgebra.one.reindex Subtype.val).congr
    intro i
    rw [i.property]
    erw [(b i.val).E.identity]
    rfl
  · let e := @Subtype.val α (fun i => g i ≠ 1)
    let v := h.reindex e
    exact v.visible.readUnit _ _ v.sourceSpan v.sourceSpan (fun i => (g (e i)).val)
      (hg.reindex e) (fun i => (b (e i)).E.coeff (g (e i)))
      (fun i => hs (e i) _ i.property)

theorem motion (hs : ∀ i, (b i).Selected) (g : ∀ i, (b i).eligible)
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Word Γ (fun i => (b i).endRow ((b i).motion (g i))) := by
  have u := h.normalized hs g hg
  apply h.packAt
  intro β Δ e inc j hj
  have q := h.pull (Δ := Δ) e inc.port inc.value
  have w := q.visible.adjusted (fun i => (g (e i)).val)
    (fun i => (b (e i)).E.coeff (g (e i))) (hg.weaken inc) (u.weaken inc)
    _ (q.expand _ (q.axis j hj))
  apply q.contract
  exact w.congr fun i => congrArg (b (e i)).x.vector
    ((b (e i)).E.lift_apply (g (e i)) ((b (e i)).subBasis (j i))).symm

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
