module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMeasuredTable
public import GIMachine.Quartic.Affine.TopOnly.Columns
public import GIReduce.LogSquared.Coordinates.ObservedIdentity

@[expose] public section

/-! # Construct a realizing stabilizer element by paired column sifting -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape
open GI.Position.Batches GI.Vector.Coordinates
open GI.RAM.First.Atom
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (hc : ∀ i, compress (y i).D (a i))


include h ha in
theorem liftAlphabet
    (hn : Num Γ (fun i => Physical.count (y i).D (a i) (hc i)))
    (gen : PermList Γ (fun i => (stabRows (y i).N.gens (RightAction.ofPerm (y i).D.activePerm)
      (a i)).map (letterPerm (y i).D (a i) (hc i))))
    (t : ∀ i, Perm (Physical.count (y i).D (a i) (hc i)))
    (ht : Scan.Table Γ t) (hm : ∀ i, t i ∈ (letterPerm (y i).D (a i) (hc i)).range) :
    ∃ g : ∀ i, (y i).D.slotFix (a i), Scan.Table Γ (fun i => (y i).act (g i).val) ∧
      ∀ i, letterPerm (y i).D (a i) (hc i) (g i) = t i := by
  let l := fun i => stabRows (y i).N.gens (RightAction.ofPerm (y i).D.activePerm) (a i)
  let u := fun i => (y i).act.comp ((y i).D.slotFix (a i)).subtype
  let v := fun i => MonoidHom.id (Perm (Physical.count (y i).D (a i) (hc i)))
  let π := fun i => letterPerm (y i).D (a i) (hc i)
  have w : PermList Γ (fun i => (l i).map (u i)) := by
    apply Word.congr ((layers h).activeStabilizer a ha)
    intro i
    apply congrArg (Codec.permutation _).list.put
    have eq : (l i).map Subtype.val = Sift.stabilizerList
        (RightAction.ofPerm (y i).D.activePerm) (a i) (y i).N.gens := by
      unfold l stabRows
      rw [List.map_pmap]
      exact (List.pmap_eq_map (f := id) _).trans (List.map_id _)
    exact (congrArg (List.map (y i).act) eq.symm).trans (List.map_map ..)
  have w' := TopOnly.Columns.pick u v π l h.data.degree hn w gen t ht
  refine ⟨fun i => Lifts.preimage (u i) (v i) (π i) (l i) (t i),w',fun i => ?_⟩
  have hu : Function.Injective (u i) :=
    ((layers h).view i).faithful.comp ((y i).D.slotFix (a i)).subtype_injective
  apply (Lifts.preimage_spec (u i) (v i) hu Function.injective_id (π i) (l i) (t i) _).2
  rw [show listGroup (l i) = ⊤ from stabRows_generated _ _ _ (y i).N.generated,Subgroup.map_top]
  exact hm i

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
