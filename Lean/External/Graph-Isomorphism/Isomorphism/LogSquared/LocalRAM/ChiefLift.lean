module

public import Isomorphism.LogSquared.LocalRAM.ChiefRecode

@[expose] public section

/-! # Recovering full preimages with the original ordered kernel generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.RAM.Quartic.Aligned.Common
open Refinement GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α}

namespace Endpoints
variable {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] {b s d : α → ℕ}
    (D : ∀ i, Projection (d i) (s i) (b i) (H i) (G i))
    {K : ∀ i, Subgroup (G i)} (C : ∀ i, Chain (G i) (b i) (K i))

theorem project (hs : Num Γ s) (hb : Num Γ b)
    (hx : Scan.Batch Γ (fun i => (D i).base.gens.map (First.Factor.visible (D i))))
    (hy : Word Γ (fun i => Refinement.tape (D i).target (C i))) :
    Word Γ (fun i => Refinement.tape (D i).base.action ((D i).chain (C i))) := by
  let l := fun i => lists (C i)
  have hr := Word.congr hy (fun i => (fields_eq (D i).target (C i)).symm)
  have mapped : Word Γ (fun i => fields ((l i).map
      (fun z => nodeCode (D i).base.action ((D i).generators z)))) := by
    apply recode l (fun i => nodeCode (D i).target)
      (fun i z => nodeCode (D i).base.action ((D i).generators z)) hr
    let n := fun i => (l i).length
    intro h
    exact First.Joint.Lift.first_word (Γ := Γ.bindFin n)
      (s := fun z => s z.1) (b := fun z => b z.1) (d := fun z => d z.1)
      (H := fun z => H z.1) (P := fun z => G z.1) (fun z => D z.1) (fun z => (l z.1).get z.2)
      (hs.liftFin n) (hb.liftFin n) (hx.liftFin n) h
  apply Word.congr mapped
  intro i
  rw [← fields_eq,preimage,List.map_map]
  rfl

end Endpoints

end GI.LogSquared.Wide.Wire.TablesRun
end
