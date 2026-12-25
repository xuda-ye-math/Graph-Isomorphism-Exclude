module

public import Isomorphism.LogSquared.ProjectionRAM.Compact

@[expose] public section

/-! # Recover exactly the shortened paired reply at the only position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
open GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine (Call Valid)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
namespace ModuleStep
attribute [local instance] Call.v
variable {K : GI.LogSquared.Cyclic.Block}
open GI.Quartic.Large.Linear.Engine.Affine (model index arg input inside fixed_one)
open GI.Faithful.Layer.Site (shift_exact)
variable (y : Site x) (v : y.B.VectorLayer y.U)
namespace Routine
variable (R : Routine K j)

abbrev solved := R.run (call y v).problem (origin (call y v))
abbrev answer := (R.leaf y v (index x.x) (input x.x y.z.data)
  (Engine.Affine.site x.x y.B y.U y.z.data v (agrees y))
  (Engine.Affine.small x.x y.z.data)).data.answer

def step : y.Result :=
  ⟨Inflated.linear y.hu y.z (R.leaf y v),
    fun _ ha => Inflated.linear_length y.hu y.z (R.leaf y v) ha,(R.solved y v).log⟩

theorem bill : WindowCall.Account K R.l R.a R.b x (R.step y v).log :=
  let h := R.priced _ (origin (call y v))
  ⟨h.count,h.events⟩

theorem compressed :
    (fixedRun x.x.t.pairDomain (R.leaf y v) (arg x.x y.z.data)
      (inside x.x y.B y.U y.z.data v (agrees y))).data.answer =
    (model x.x).shorten (R.answer y v) :=
  fixed_one (model x.x) (index x.x) (Engine.Affine.unique x.x)
    (arg x.x y.z.data) (inside x.x y.B y.U y.z.data v (agrees y))
    x.x.t.pairDomain (R.leaf y v) rfl

theorem present (a : (model x.x).Pair) (ha : x.x.t.agrees y.U a)
    (he : arg x.x y.z.data = a) :
    (model x.x).answer ((model x.x).shorten (R.answer y v)) =
      (model x.x).answer (fixedRun x.x.t.pairDomain (R.leaf y v)
        a (fun _ hy => ha _ hy)).data.answer := by
  subst a
  rw [← R.compressed]

theorem restore :
    (if (GI.RAM.QuarticProjection.Cyclic.pairs x.x.t y.z.data).headD false then
      (model x.x).answer ((model x.x).shorten (R.answer y v)) else [false]) =
      GI.RAM.QuarticProjection.Cyclic.pairs x.x.t (R.step y v).out.data := by
  symm
  dsimp only [step]
  unfold Inflated.linear
  split
  · rename_i h
    unfold GI.RAM.QuarticProjection.Cyclic.pairs Pullback.reply
    conv_rhs => rw [h]
    rfl
  · rename_i a h
    have eq := R.present y v a (agrees y a h) (by rw [arg,h]; rfl)
    unfold GI.RAM.QuarticProjection.Cyclic.pairs Pullback.reply
    conv_rhs => rw [h]
    exact eq.symm

end Routine
end ModuleStep

end GI.LogSquared.ProjectionRAM
end
