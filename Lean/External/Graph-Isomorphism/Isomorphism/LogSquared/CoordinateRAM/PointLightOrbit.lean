module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightRegular

@[expose] public section

/-! # Form the exact coefficient rows by running the cyclic orbit of the identity -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
theorem listedOperators {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {G : α → Type} (ds : ∀ i, List (V i →ₗ[ZMod (p i)] ZMod (p i)))
    (gs : ∀ i, List (G i)) (op : ∀ i, G i → V i → V i)
    (f : ∀ i, G i → Perm (n i)) (hn : Num Γ n) (w : PermList Γ (fun i => (gs i).map (f i)))
    (run : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => f (e i) (g i)) →
      ∀ v : ∀ i, V (e i), Word Δ (fun i => Elimination.row (ds (e i)) (v i)) →
        Word Δ (fun i => Elimination.row (ds (e i)) (op (e i) (g i) (v i)))) :
    BlockRun.Operators ds gs op Γ := by
  refine ⟨Atom.Probe.count (l := gs) (f := f) w,?_⟩
  intro β Δ e inc j hj
  exact run inc (fun i => (gs (e i)).get (j i)) (Atom.Probe.get
    (l := fun i => gs (e i)) (f := fun i => f (e i)) (w.weaken inc) (hn.weaken inc) (i := j) hj)

namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

open GI.FiniteAlgebra.ExtensionRows PointBoard.Correction
attribute [local instance] ground small fullTower smallTower

attribute [local instance] endModule endTower
namespace Physical
variable (h : Physical Γ q)
include h

variable (p : PermList Γ (fun i => (q i).gens.map ((q i).l.allowedAction (q i).u)))
include p

theorem regular :
    BlockRun.Operators (fun i => (q i).cols.tests) (fun i => (q i).gens)
      (fun i g T => (Scalar.regular (q i).E).action.act g T) Γ := by
  apply listedOperators (fun i => (q i).cols.tests) (fun i => (q i).gens)
    (fun i g T => (Scalar.regular (q i).E).action.act g T)
    (fun i => (q i).l.allowedAction (q i).u) h.board.tests.toLengths.total p
  intro β Δ e inc
  exact (h.pull inc).rightAction

theorem orbit : Word Γ (fun i => Elimination.rows (q i).cols.tests (q i).terms) :=
  BlockRun.orbit (p := fun i => (q i).a.p) (V := fun i => (q i).EndSpace)
    (K := fun i => (q i).u.F) (G := fun i => ↥((q i).l.Eligible (q i).u))
    (C := fun i => (q i).u.F) (b := fun i => (q i).s.field)
    (fun i => (q i).slotBasis) (fun i => Scalar.regular (q i).E)
    (fun i => (q i).gens) h.field (h.count.mul h.count) (h.regular p)
    (fun _ => 1) h.identity

theorem testCount : Num Γ (fun i => (q i).terms.length) :=
  Elimination.count (cs := fun i => (q i).cols.tests) (xs := fun i => (q i).terms) (h.orbit p)

end Physical
end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
