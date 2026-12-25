module

public import Isomorphism.LogSquared.FrameRAM.StackAssemble

@[expose] public section

/-! # Restrict both faithful actions to the very same subgroup used by the comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks

structure Host (G : Type) [Group G] where
  Y : Type
  [finite : Fintype Y]
  [eqY : DecidableEq Y]
  z : Limits
  panel : Panel z
  incl : G →* Full panel.T Y
  injective : Function.Injective incl
  degree : ℕ
  act : G →* Perm degree
  faithful : Function.Injective act

attribute [instance] Host.finite Host.eqY

def Host.atGroup {G : Type} [Group G] (u : Host G) (L : Subgroup G) (s : Seeds L) : Route L where
  Y := u.Y
  z := u.z
  panel := u.panel
  incl := u.incl.comp L.subtype
  injective := u.injective.comp L.subtype_injective
  degree := u.degree
  act := u.act.comp L.subtype
  faithful := u.faithful.comp L.subtype_injective
  seeds := s

end Stacks

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

structure Access (Γ : Formula.Context α) (d : ∀ i, Data (M i))
    (u : ∀ i, Stacks.Host (G i)) : Prop where
  band : Visible Γ d
  algebra : Nonunit.Visible Γ (fun i => (d i).algebra)
  degree : Num Γ (fun i => (u i).degree)
  source : Word Γ (fun i => (d i).sourceWord)
  target : Word Γ (fun i => (d i).targetWord)
  move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => (u (e i)).act (g i)) →
    Action Δ (fun i => d (e i)) g
  twist : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => (u (e i)).act (g i)) →
    ∀ v : ∀ i, A (e i), Word Δ (fun i => vector (d (e i)).algebra (v i)) →
      Word Δ (fun i => vector (d (e i)).algebra ((M (e i)).action.twist (g i) (v i)))

variable {u : ∀ i, Stacks.Host (G i)} (h : Access Γ d u)
include h

theorem Access.carried (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (u i).act (g i))) :
    Word Γ (fun i => matrix (d i).basis ((d i).carried (g i))) := by
  apply h.band.carried g h.target
  intro m
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact h.move inc (fun z => (g z.1)⁻¹)
    (((hg.inv h.degree).liftFin m).congr fun z => by simp)

end Bands

end GI.LogSquared.FrameRAM
end
