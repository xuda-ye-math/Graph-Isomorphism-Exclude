module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Copy

@[expose] public section

/-!
# The number of a transported type

The encoding is the separating endomorphism row. Locating the row
after conjugation gives the exact position in the original type list.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Source

theorem projection_injective (s : Source) : Function.Injective s.projection := by
  intro a b he
  exact Subtype.ext (Subtype.ext
    (GI.RAM.First.Quartic.Inflation.Affine.Principal.LabelStep.row_injective s.N he))

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem index (a : ∀ i, (u i).Label) (ha : Word Γ (fun i => (u i).projection (a i))) :
    Num Γ (fun i => ((u i).number (a i)).val) := by
  let n := fun i => (u i).roster.length
  let test := fun i (j : (u i).Index) => (u i).projection ((u i).roster.get j) =
    (u i).projection (a i)
  have left := (h.liftFin n).projection Sigma.snd (Num.finIndex Γ n)
  have eq := GI.RAM.First.Quartic.Inflation.Affine.Principal.equal_num left (ha.liftFin n)
  apply firstFin h.count (p := test) eq (fun i => (u i).number (a i))
  · intro i
    exact congrArg (u i).projection ((u i).at_number (a i))
  intro i j hj he
  have h' := (u i).projection_injective he
  exact hj.ne (congrArg Fin.val (((u i).number_get j).symm.trans (congrArg (u i).number h')))

theorem moved (a : ∀ i, (u i).Label) (ha : Word Γ (fun i => (u i).projection (a i)))
    (g : ∀ i, (u i).N.G) (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i))) :
    Word Γ (fun i => (u i).projection ((u i).labels.act (a i) (g i))) :=
  h.leaf.conjugateRow (fun i => (u i).view) g hg (fun i => (a i).val.val) ha

theorem movedIndex (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (u i).N.G) (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i))) :
    Num Γ (fun i => ((u i).number ((u i).labels.act ((u i).roster.get (j i)) (g i))).val) :=
  h.index _ (h.moved _ (h.projection j hj) g hg)

end Fields


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
