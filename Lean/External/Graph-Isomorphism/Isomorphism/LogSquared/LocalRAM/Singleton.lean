module

public import Isomorphism.LogSquared.LocalRAM.ChosenTag

@[expose] public section

/-!
# Locating a regular singleton from a faithful permutation

Use the membership predicate on the displayed alphabet. No equality
between the order of the marks and any external enumeration of the
group is necessary for this lookup.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks (Catalogue)

namespace Tag

variable {α : Type} {Γ : Context α} {v : α → Atom.View}
    {l : ∀ i, List (v i).G} {g : ∀ i, (v i).G}
open GI.Height.Compute GI.Tables.Fixed.Recognition

variable {x : α → Catalogue} (h : Catalogue.Display Γ x) (hs : ∀ i, (x i).degree = 0)

theorem member_iff (y : Catalogue) (small : y.degree = 0) (t : y.v.G)
    (hmem : ({t} : Finset y.v.G) ∈ y.alpha.points) (k : y.alpha.Index) :
    t ∈ y.alpha.points.get k ↔ k = y.alpha.lookup {t} hmem := by
  constructor
  · intro ht
    apply y.alpha.nodup.injective_get
    rw [y.alpha.at_lookup,y.regular_value small k]
    rw [y.regular_value small k,Finset.mem_singleton] at ht
    exact congrArg (fun z => ({z} : Finset y.v.G)) ht.symm
  rintro rfl
  rw [y.alpha.at_lookup]
  exact Finset.mem_singleton_self _

include h hs

theorem locate (t : ∀ i, (x i).v.G) (ht : Scan.Table Γ (fun i => (x i).v.act (t i)))
    (hmem : ∀ i, ({t i} : Finset (x i).v.G) ∈ (x i).alpha.points) :
    Num Γ (fun i => ((x i).alpha.lookup {t i} (hmem i)).val) := by
  let n := fun i => (x i).alpha.points.length
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.locate h.size
  apply ((h.liftFin n).member Sigma.snd (Num.finIndex Γ n)
    (fun i => t i.1) (ht.liftFin n)).congr
  exact fun i => congrArg bit (propext (member_iff _ (hs i.1) _ (hmem i.1) i.2))

end Tag

end Bilateral
end GI.LogSquared.Wide.Wire
end
