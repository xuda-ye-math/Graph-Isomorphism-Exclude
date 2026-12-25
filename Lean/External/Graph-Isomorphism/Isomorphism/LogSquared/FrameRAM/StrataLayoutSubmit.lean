module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEncode
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutCharge
public import Isomorphism.LogSquared.FrameRAM.StrataArchiveSubmit
public import Isomorphism.LogSquared.FrameRAM.CascadeDualPaid

@[expose] public section

/-! # Charge a serialized strict comparison by its prime dimension -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
namespace Board
namespace Read
variable {α : Type} {Γ : Formula.Context α} {q : α → Board}
variable (h : Read Γ q)
include h
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
variable {m : α → ℕ} {X : α → Type}
    (j : ∀ i, Cyclic (ZMod (q i).p) (q i).G (m i) (X i))
    (v : ∀ i, Bases ((q i).entry (j i)))

variable {N : α → ℕ} (s : ∀ i, (q i).Sized (j i) (v i) (N i)) (k : α → ℕ)

theorem paid (hn : Num Γ N) (task : Packet.Read Γ (shapes q j v))
    (c : α → Control) (w : α → ℕ) (f : α → Policy)
    (eqr : ∀ i, (q i).r = (c i).x.r) (eqW : ∀ i, (q i).W = (c i).x.W)
    (eqk : ∀ i, k i + 1 = (c i).x.k) (equ : ∀ i, (q i).u = (c i).x.u / 2)
    (hw : ∀ i, currentWidth (q i).d.b (q i).s.B ≤ w i)
    (leg : ∀ i, (c i).legal ((q i).pack (j i) (v i) (s i) (k i)).page.initial) :
    Paid Γ c w f m (Y := fun i => Stack.Reply (shapes q j v i).solutions)
      (fun i z => (shapes q j v i).output z.answer) := by
  let t := fun i => ((q i).pack (j i) (v i) (s i) (k i)).page.initial
  obtain ⟨z,b⟩ := Archive.submit (h.decoded j v s k hn task) f
  refine ⟨fun i => [t i],z,b,fun i => ⟨?_,?_⟩⟩
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact leg i
  simp only [debit,List.map_singleton,List.sum_singleton]
  exact (q i).charge (j i) (v i) (s i) (k i) (c i).x (eqr i) (eqW i) (eqk i)
    (equ i) (h.cap i) (hw i)

end Read
end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
