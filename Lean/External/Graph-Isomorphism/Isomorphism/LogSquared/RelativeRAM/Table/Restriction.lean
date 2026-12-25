module

public import Isomorphism.LogSquared.RelativeRAM.Table.Nested

@[expose] public section

/-! # Shifting and restricting every cell, including off-subgroup entries -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (columns alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {s : α → Spot}

open GI.RAM.First.Quartic GI.Quartic.TableRAM.Primitive.Labelled

theorem Spot.shift_eq (u : Spot) (i j : Fin u.q) :
    (u.T.adjusted i j).map (GeneratorCoset.project u.R.action) =
      Adjusted.adjusted u.raw i j := by
  unfold Aligned.adjusted
  erw [Fixed.shift_project,map_inv]
  rfl

namespace Marked
variable (k : Marked Γ s)
include k

theorem shifted : Word Γ (fun i => Focus.grid (s i).R (s i).T.adjusted) := by
  apply (Adjusted.adjusted_word (v := fun i => (s i).raw) k.raw).congr
  intro i
  exact congrArg (Tables.Packet.matrixCodec (s i).x.s (s i).q).put
    (funext fun a => funext fun b => ((s i).shift_eq a b).symm)

theorem clipped (a b : ∀ i, Fin (s i).q)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => (s i).localGroup.reply ((s i).child (a i) (b i))) := by
  have cell := Focus.grid_cell (R := fun i => (s i).R) (M := fun i => (s i).T.adjusted)
    k.size k.arity k.shifted a b ha hb
  have motion : LabelScheme.Actions Γ (fun i => (s i).R) (fun i => (s i).σ) :=
    ⟨k.size,k.parents,k.actions⟩
  exact Clusters.Clip.reply motion (fun i => (s i).a) k.left
    (fun i => (s i).T.adjusted (a i) (b i)) cell

theorem restricted : Word Γ (fun i => Focus.grid (s i).K.base (s i).child) := by
  let q := fun i => (s i).q
  let p := fun i : Σ i, Fin (q i) => q i.1
  have f := k.pull (e := Sigma.fst) (Δ := Γ.bindFin q) ⟨some,fun _ _ => rfl⟩
  have g := f.pull (e := Sigma.fst) (Δ := (Γ.bindFin q).bindFin p) ⟨some,fun _ _ => rfl⟩
  apply Focus.grid_word (R := fun i => (s i).K.base) (M := fun i => (s i).child) k.arity
  exact g.clipped (fun i => i.1.2) Sigma.snd ((Num.finIndex Γ q).liftFin p)
    (Num.finIndex _ p)

end Marked

end GI.LogSquared.Wide.Wire.RelativeRun
end
