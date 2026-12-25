module

public import Isomorphism.LogSquared.RelativeRAM.Power.Matrix

@[expose] public section

/-! # A decreasing tower with the unconsumed parent labels as its schedule -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
variable {x : Fiber} {V : ℕ}

def plan {G : Type} [Group G] {B V : ℕ} : {n : ℕ} → {ρ : RightAction G (Fin n)} →
    Star.Tower B V ρ → Bits
  | _, _, .root _ => []
  | _, _, .step p _ _ up => Driver.frame (legend p) ++ plan up

structure State (x : Fiber) (V : ℕ) where
  n : ℕ
  ρ : RightAction x.H (Fin n)
  T : Star.Tower (Wide.width x.X.d x.X.w) V ρ
  M : Cells x.H n
  fixed : x.denote.ker ≤ ρ.toPerm.ker

namespace State

variable (u : State x V)
abbrev packetOf := packet x.D.base u.ρ u.M
abbrev input := Driver.frame (plan u.T) ++ u.packetOf.encode
abbrev climb := Star.climb x.D.base (x.h.port.pull x.D.embed)
  x.relations x.rel_exact u.T u.fixed u.M
abbrev solve := Gate.send x.h.cap u.climb

theorem positive : 0 < u.n := by
  obtain ⟨n,ρ,T,M,hf⟩ := u
  cases T with
  | root => exact Nat.zero_lt_one
  | step _ _ h _ => exact lt_of_le_of_lt (Nat.zero_le _) h

variable {n m : ℕ} {ρ : RightAction x.H (Fin n)} {σ : RightAction x.H (Fin m)}
  (p : Layer ρ σ) (h : Star.Limits (Wide.width x.X.d x.X.w) V p)
  (M : Cells x.H n) (hf : x.denote.ker ≤ ρ.toPerm.ker)

abbrev layer : Stage := ⟨⟨x,n,m,ρ,σ,p,M,hf⟩,V,h⟩

def next : State x V → State x V
  | ⟨_,_,.root ρ,c,hf⟩ => ⟨1,ρ,.root ρ,c,hf⟩
  | ⟨_,_,.step p h _ up,c,hf⟩ => ⟨_,_,up,(layer (x := x) p h c hf).rows,Row.parent_fixed p hf⟩

def emit : State x V → Script
  | ⟨_,_,.root _,_,_⟩ => []
  | ⟨_,_,.step p h _ _,c,hf⟩ => x.X.log (layer (x := x) p h c hf).matrix

end State

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
