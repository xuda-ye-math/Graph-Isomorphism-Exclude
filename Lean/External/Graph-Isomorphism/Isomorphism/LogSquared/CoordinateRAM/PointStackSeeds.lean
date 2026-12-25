module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackComplements

@[expose] public section

/-! # Read both seed vectors and apply ambient operators on the native tape -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan GI.FiniteAlgebra.ExtensionRows
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))

variable (l : ∀ i, Reached (d i)) (g : ∀ i, (l i).Batch)

def Seeds (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let a := fun i => Coordinates.fromBasis (tower (s i).field (s i).basis)
  Word Γ (fun i => Elimination.row (a i).tests (u i).left) ∧
    Word Γ (fun i => Elimination.row (a i).tests (u i).right)

theorem Seeds.pull (h : Seeds s Γ) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Seeds (fun i => s (e i)) Δ := by
  unfold Seeds at *
  exact ⟨h.1.weaken inc,h.2.weaken inc⟩

def Acts (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let a := fun i => Coordinates.fromBasis (tower (s i).field (s i).basis)
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ z : ∀ i, (x (e i)).D.lifted.ambient,
    Scan.Table Δ (fun i => (x (e i)).fullAction (z i)) →
    ∀ v : ∀ i, (u (e i)).V, Word Δ (fun i => Elimination.row (a (e i)).tests (v i)) →
      Word Δ (fun i => Elimination.row (a (e i)).tests
        ((Reached.space (u (e i))).action.act (z i) (v i)))

theorem Acts.pull (h : Acts s Γ) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Acts (fun i => s (e i)) Δ := by
  intro γ Θ f nxt
  exact h (e := e ∘ f) ⟨nxt.port ∘ inc.port,fun i z =>
    (nxt.value (inc.port i) z).trans (inc.value i (f z))⟩

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
