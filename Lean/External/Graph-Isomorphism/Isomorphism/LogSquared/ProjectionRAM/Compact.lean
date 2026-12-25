module

public import Isomorphism.LogSquared.ProjectionRAM.Routine

@[expose] public section

/-! # Single-position affine input from the previous paired reply -/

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

theorem agrees (a : GeneratorCoset (x.x.t.Source × x.x.t.Source))
    (ha : y.z.data.answer = some a) : x.x.t.agrees y.U a := by
  intro p hp
  exact ((y.z.exact p).mp (ha.symm ▸ hp)).2.2

def call : Valid j where
  d := x.x.d
  N := x.N
  t := x.x.t
  B := y.B
  U := y.U
  hb := y.hb
  v := v
  j := index x.x
  a := input x.x y.z.data
  e := Engine.Affine.site x.x y.B y.U y.z.data v (agrees y)
  hd := x.x.hd
  h := x.size
  he := rfl
  hl := Engine.Affine.small x.x y.z.data

namespace Routine
variable (R : Routine K j)

def leaf : AtOne (x.x.t.quotient y.B) (y.B.passage y.U v.strict.le)
    (LogSquaredBudget R.a R.b x.N x.x.d) :=
  fun i a e hl =>
    let t := x.x.t
    let z : Valid j := ⟨⟨x.x.d,x.N,t,y.B,y.U,y.hb,v,i,a,e⟩,x.x.hd,x.size,rfl,hl⟩
    let _ := ChiefStep.section_normal (B := y.B.group) (U := y.U.group)
    let hg : GammaHat x.x.d y.B.cover.denote := (y.B.enlarge y.hb).classBound
    let r := R.run z.problem (origin z)
    let hk := y.B.kernel y.U v.strict.le
    ⟨⟨GI.Faithful.Layer.Site.shift t.pairDomain e (y.B.factor y.U) hg hk (y.B.chart y.U) r.value,1⟩,
      shift_exact t.pairDomain e (y.B.factor y.U) hg hk (y.B.chart y.U) r.value,
      le_rfl,fun _ => r.log.length,by
        change r.log.length ≤ 1 * _
        rw [one_mul]
        exact (R.priced _ (origin z)).count⟩

end Routine
end ModuleStep

end GI.LogSquared.ProjectionRAM
end
