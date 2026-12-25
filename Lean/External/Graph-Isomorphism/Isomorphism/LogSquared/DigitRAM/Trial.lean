module

public import Isomorphism.LogSquared.DigitRAM.Invisible
public import Isomorphism.LogSquared.WideRAM.Pull
public import Isomorphism.LogSquared.ProjectionRAM.Input

@[expose] public section

/-! # One wreath comparison with an arbitrary left coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM.Fiber
open GI.Vector.Affine GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Faithful
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Coordinate
open GI.LogSquared.ScalarTable
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
    (hs : N.action.Simple) (x : N.VectorPair)
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}

open GI.LogSquared.Wide.Change GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.QuarticProjection.Inflation.Chief (outer)
open GI.RAM.QuarticProjection.Listed.Anchor (local_table)
open GI.RAM.First.Quartic.LabelScheme
open GI.Quartic.Large.Linear


structure Trial (j r : ℕ) where
  s : Site j r
  q : ℕ
  pos : 1 ≤ q
  le : q ≤ s.k
  l : GeneratorCoset (Wreath s.u.M.G (Fin q))
  z : GeneratorCoset (Wreath s.u.M.G (Fin q))

namespace Trial
variable (t : Trial j r)
abbrev act := Wreath.numbered t.q t.s.u.u
abbrev proj := encode t.s.R t.q
abbrev ker := invisibleRows t.s.H t.q

def ask : TopQuestion t.s.k where
  J := t.s.H.top
  q := t.q
  positive := t.pos
  short := t.le
  left := send t.proj t.ker t.l
  right := send t.proj t.ker t.z
  left_full := ScalarTable.full t.s.H _
  right_full := ScalarTable.full t.s.H _

theorem inj : Function.Injective t.act := Wreath.numbered_injective _ _ t.s.u.view.faithful

theorem encode_eq : t.ask.faithful.comp t.proj = t.act := by
  apply MonoidHom.ext
  intro g
  apply congrArg (Wreath.blockNumbering t.q t.s.u.m).permCongrHom
  apply congrArg (Equiv.Perm.sumCongrHom _ _)
  refine Prod.ext rfl ?_
  apply Equiv.ext
  intro y
  change (Wreath.action (Fin t.q) (RightAction.ofPerm t.s.u.u.range.subtype)).act y
    (t.proj g)⁻¹ = (Wreath.action (Fin t.q) (RightAction.ofPerm t.s.u.u)).act y g⁻¹
  erw [← map_inv t.proj g]
  rfl

abbrev small := coordinates t.s.H t.s.f
theorem small_exact : t.small.ker = (t.ask.J.powerCover 1).denominator :=
  coordinates_exact t.s.H t.s.f t.s.hf

variable (K : Cyclic.Block)
abbrev solved := (ScalarTable.solve t.ask t.small t.small_exact K).1
abbrev log := Base.script K t.ask t.small t.small_exact
def restore := back t.proj t.ker t.l t.act t.ask.faithful t.inj t.ask.faithful_injective (t.solved K)

theorem restored :
    (GeneratorCoset.interpret (t.restore K)).solutions = t.l.solutions ∩
      ((quotient t.s.H t.q) ⁻¹' (quotient t.s.H t.q '' t.z.solutions)) :=
  back_exact t.proj (Wreath.map (Fin t.q) t.s.H.cover.project) t.ker (rows_exact t.s.H _) t.l t.z
    t.act t.ask.faithful t.inj t.ask.faithful_injective _ (ScalarTable.correct t.ask t.small t.small_exact K).1

theorem cost {D N k : ℕ} (hd : t.s.k ≤ Listed.limit D N k) (hs : t.s.u.m ≤ N^6) :
    ModuleStep.Budget K (Base.width k) 0 7 D N (t.log K) :=
  Base.priced K t.ask t.small t.small_exact hd t.s.ha hs

end Trial

end GI.LogSquared.DigitRAM.Fiber
end
