module

public import Isomorphism.LogSquared.LeafRAM.Recover
public import Isomorphism.LogSquared.LeafRAM.Transfer
public import Isomorphism.LogSquared.LeafRAM.Lines
public import Isomorphism.LogSquared.LeafRAM.Sample
public import Isomorphism.LogSquared.LeafRAM.Descent

@[expose] public section

/-! # Measured interfaces before any permutation-source substitution -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

/-- Each line query returns the whole transporter. This equality is in
the actual label stabilizer, before applying the permutation encoding. -/
def LineBound (k : ℕ) : Prop :=
  ∃ (p : Program) (a b : ℕ), ∀ r : LineQuery k main c pol,
    ∃ z : GI.Tables.Answer (stabilizerAt r.site r.i),
      GI.FiniteAlgebra.Transport.answers z =
        LineCorrection.lines ((CoordinatePlay.family r.site).fixed (atRow r.site r.i))
          r.q.1 r.q.2 ∧
      RunsIn p (header r.x.d r.packet) (Solvable.reply (rowAct r.site r.i) z)
        (LogSquaredBudget a b (header r.x.d r.packet).length r.x.d)

theorem all_lines (k : ℕ) : LineBound main c pol k := by
  obtain ⟨p,a,b,run⟩ := LineQuery.measured main c pol k
  refine ⟨p,a,b,?_⟩
  intro r
  obtain ⟨z,out,ans⟩ := r.computes
  exact ⟨z,ans,out ▸ run r⟩

/-- For each fixed numerical exponent the caller may request any number of
distinct rows and slots. The coefficient data, the label permutation, the
crossing element and the line pair are ordinary bit strings. -/
structure Programs (k : ℕ) : Prop where
  labels : Executes (fun x : Leaf k => x.d) Leaf.body
    (fun x => layout (x.chart main c pol))
  projections : Executes (fun r : Projection k => r.x.d)
    (Projection.packet main c pol) (Projection.output main c pol)
  separates : ∀ x : Leaf k, Function.Injective (coordinates (x.chart main c pol))
  powers : Executes (fun r : Sample k => r.x.d) Sample.packet (Sample.output main c pol)
  transport : Executes (fun r : Arrow k main c pol => r.x.d) Arrow.packet Arrow.output
  lines : LineBound main c pol k

theorem install (k : ℕ) : Programs main c pol k :=
  ⟨layout_measured main c pol k,Projection.measured main c pol k,
    fun x => total (x.chart main c pol),Sample.measured main c pol k,
    Arrow.measured main c pol k,all_lines main c pol k⟩

/-- Construct the packet without any supplied chief series or extension
field. For every valid slot estimate the same computation prepares the
leaf expected by the other programs. -/
theorem reach :
    ∃ (P : Program) (b : ℕ), ∀ x : Root,
      RunsIn P x.packet x.reply ((x.packet.length+2)^b) ∧
      x.last.embed.range.index ≤ x.N.dimension ∧
      x.rank * x.delta = x.last.child.dimension ∧
      x.last.child.dimension ≤ x.N.dimension ∧
      (∏ i, x.width i) ≤ x.delta ∧
      (∀ i, Nat.card (x.chief.movingType i) ∣ Nat.card x.N.action.left.range) ∧
      ∀ k (h : x.Slots k),
        x.output = Driver.frame (Affine.Principal.projection x.last) ++ (x.leaf h).body := by
  obtain ⟨P,b,run⟩ := Root.prepare
  refine ⟨P,b,fun x => ?_⟩
  obtain ⟨hi,hr,hn,hw⟩ := x.dimensions
  exact ⟨run x,hi,hr,hn,hw,x.slot_order,fun _ h => x.layout h⟩

end GI.LogSquared.Wide.Wire.LeafPlay
end
