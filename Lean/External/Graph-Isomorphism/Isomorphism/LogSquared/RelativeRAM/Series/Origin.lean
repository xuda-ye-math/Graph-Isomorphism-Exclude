module

public import Isomorphism.LogSquared.RelativeRAM.Series.Execute

@[expose] public section

/-! # Initial recursive request for the exact lifted affine series -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

def origin (main : GI.CFSG) (z : Problem) (a : z.abelian) : Node z.x where
  B := (cover z.x.D z.ρ).project.ker
  C := z.chief
  narrow := affine_narrow z.x.D z.ρ z.hp z.hn a _
  product := (mass z.x.D z.ρ z.hp z.hn main _).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  n := z.n
  pos := positive z.ρ z.hp
  rows := (z.hn.trans (capacity z.x)).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  ρ := z.ρ
  kernel := z.ρ.toPerm.ker_rangeRestrict.le
  M := z.M
  fixed := VisibleTable.at_bottom z.x.D z.ρ z.hf
  legal := z.legal

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}

variable (k : Known Γ p) (a : ∀ i, (p i).abelian)
include k

theorem initial (main : GI.CFSG) :
    Word Γ (fun i => (origin main (p i) (a i)).input) :=
  (Fields.frame_word (k.pulled main)).append
    (packet_columns (fun i => (p i).x.D.base) (fun i => (p i).ρ) (fun i => (p i).M)
      k.coords.size k.rows k.cols k.grid)

theorem visible : Num Γ (fun i => allowance (p i).x) :=
  Cap.fixed_power k.capacity massPower

theorem limit (main : GI.CFSG) :
    Num Γ (fun i => room (p i).x (origin main (p i) (a i)).input.length) :=
  let W := visible k
  let X := (Cap.fixed_power W 4).add (Num.const Γ 16)
  ((initial k a main).length.add (Cap.fixed_power X 14)).add (Cap.fixed_power W 8)

end GI.LogSquared.Wide.Wire.RelativeCascade
end
