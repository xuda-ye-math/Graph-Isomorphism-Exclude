module

public import Isomorphism.LogSquared.LocalRAM.ChiefEndpoint

@[expose] public section

/-! # Applying a uniform list operation to a variable number of framed fields -/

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

variable {X : α → Type} (l : ∀ i, List (X i)) (a b : ∀ i, X i → Bits)

theorem list_length (ha : Word Γ (fun i => fields ((l i).map (a i)))) :
    Num Γ (fun i => (l i).length) :=
  (count ha).congr (fun _ => List.length_map _)

theorem elements (ha : Word Γ (fun i => fields ((l i).map (a i)))) :
    Word (Γ.bindFin fun i => (l i).length) (fun z => a z.1 ((l z.1).get z.2)) := by
  let n := fun i => (l i).length
  apply Word.congr (Fields.indexed (l := fun z => (l z.1).map (a z.1))
    (ha.liftFin n) (Num.finIndex Γ n) (fun z => by rw [List.length_map]; exact z.2.isLt))
  intro z
  simp only [List.getElem_map,List.get_eq_getElem]

theorem recode (ha : Word Γ (fun i => fields ((l i).map (a i))))
    (step : Word (Γ.bindFin fun i => (l i).length) (fun z => a z.1 ((l z.1).get z.2)) →
      Word (Γ.bindFin fun i => (l i).length) (fun z => b z.1 ((l z.1).get z.2))) :
    Word Γ (fun i => fields ((l i).map (b i))) := by
  apply Word.congr (Fields.tabulate (f := fun i j => b i ((l i).get j))
    (list_length l a ha) (step (elements l a ha)))
  intro i
  change fields (List.ofFn (b i ∘ (l i).get)) = _
  rw [← List.map_ofFn,List.ofFn_get]

end Endpoints

end GI.LogSquared.Wide.Wire.TablesRun
end
