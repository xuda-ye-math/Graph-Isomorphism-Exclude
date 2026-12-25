module

public import Isomorphism.LogSquared.SubsetRAM.Kernel
public import GIMachine.First.Quartic.LabelScheme.Schreier

@[expose] public section

/-!
# Point orbits in the nonfaithful position action
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula Image Mixed.Cover GI.RAM.ShortRead GI.Position.Batches
open Mixed.Outer (Axis Data Read Full loop pass replay)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.LabelScheme GI.Position.Equalizer
open GI.RAM.First.Affine.Chart

abbrev reps (x : Task) (i : (deck x).X) := Sift.orbitReps (ρ x) i x.gens

namespace Input

variable {x y : ∀ i, (deck (a i)).X} (h : Input Γ a) (v : VisiblePoint Γ a x)

include h v

theorem move (g : ∀ i, (a i).G) (hg : Scan.Table Γ (fun i => (a i).act (g i))) :
    VisiblePoint Γ a (fun i => (ρ (a i)).act (x i) (g i)) := by
  exact h.motion (e := id) ⟨id,fun _ _ => rfl⟩ x v g hg

theorem compareAll :
    Seed.Matches Γ (fun i => ρ (a i)) x (fun i => (a i).act) := by
  intro β Δ e r he g u hg hu
  have k := h.pull (Δ := Δ) e r he
  have z : VisiblePoint Δ (a ∘ e) (fun i => x (e i)) := Num.pull v e r he
  apply (bit_eq_num (k.move z g hg) (k.move z u hu)).congr
  intro i
  rw [Fin.val_inj,Equiv.apply_eq_iff_eq]
  rfl

theorem orbit :
    PermList Γ (fun i => (reps (a i) (x i)).map (a i).act) :=
  Seed.stages (fun i => ρ (a i)) x (fun i => (a i).act) (fun i => (a i).gens)
    h.width h.count h.actual (fun _ => Sift.orbitReps_length _ _ _)
    (h.compareAll v)

theorem fixed :
    PermList Γ (fun i => (Sift.stabilizerList (ρ (a i)) (x i)
      (a i).gens).map (a i).act) :=
  Schreier.list (ρ := fun i => ρ (a i)) (x := x) (f := fun i => (a i).act)
    (h.compareAll v) h.width (fun i => reps (a i) (x i)) (h.orbit v)
    (fun i => (a i).gens) h.actual

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay
