module

public import Isomorphism.LogSquared.Top.RelativeRates

@[expose] public section

/-!
# Uniform terminal vector transport on a sourced relative action
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top.RelativeLeaf
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.FiniteAlgebra.Transport Focused
variable {l h q : ℕ} {A : Relative N l h q} {C : Split.Cyclic A.top.ker d l}
    (S : A.LiftList C) (main : GI.CFSG) (path : Track.Reaches R e A.profile)
    (hn : N.Bounds (VectorEntry.size j e))
    (W Q : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) {z : ℕ} (hf : z ≤ Cost.workFee j b)
    (hl : TerminalEntry.tablePower e ≤ w) (ht : required e ≤ w)

    (hwid : TerminalEntry.widthPower e ≤ w) (covers : CoverFacts) (polar : PolarFacts) (k : ℕ)

def simple :
    TerminalEntry.SimpleAt R (Early.rules e w W Q) w u (VectorEntry.size j e)
      (Cost.workFee j (topWork r w b (workRate e r w b)))
      (Cost.limit j (topCalls r w (callRate e r w))) N A.denote := by
  intro M i x hm src hp hs hx
  let Y := TerminalEntry.simple ⟨S.relations,S.relations_exact,S.relations_length⟩
    (TerminalEntry.atOrigin S main path hn (TerminalEntry.adequate hl) W Q hw hu he r hd hf) z main
    (TerminalEntry.size_degree j e) (TerminalEntry.width_fit hwid)
    (service S main path hn W Q hw hu he r hd hf hl ht covers polar k) i x hm src hp hs hx
  exact Y.widen (TerminalEntry.leaf_work hwid hn hf)
    (TerminalEntry.leaf_calls hwid j r (callRate e r w))

def solved (src : Sourced N.action (VectorEntry.size j e)) (y : N.VectorPair) :
    VectorEntry.TerminalAnswer R (Early.rules e w W Q) w u
      (Cost.workFee j (fullWork e r w b)) (Cost.limit j (fullCalls e r w)) N y := by
  let Y := TerminalEntry.solve ⟨S.relations,S.relations_exact,S.relations_length⟩
    (simple S main path hn W Q hw hu he r hd hf hl ht hwid covers polar k)
    (TerminalEntry.size_degree j e) hn src (A.joint_kernel.le.trans inf_le_right) y
  exact ⟨Y.body,Y.valid,fun f => (Y.priced f).1.trans (full_priced j e r w b),
    fun f => (Y.priced f).2.trans_eq (full_counted j e r w)⟩

end GI.LogSquared.Wide.Top.RelativeLeaf
end
