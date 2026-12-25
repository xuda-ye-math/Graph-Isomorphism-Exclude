module

public import Isomorphism.LogSquared.CoordinateRAM.PlainRows
public import GIMachine.Quartic.Affine.TopOnly.Columns

@[expose] public section

/-! # Lift a recognized inner automorphism from its paired generator columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.First.Quartic.Inflation.Affine
open scoped _root_.Classical

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)


variable {k : α → ℕ}
    (f : ∀ i, (C i).movingType (a i) →* Perm (k i))
    (inj : ∀ i, Function.Injective (f i)) (hk : Num Γ k)
    (hf : PermList Γ (fun i => (generators (C i) (a i)).map (f i)))

include h ha inj hk hf in
theorem upperRepresentative (t : ∀ i, (C i).movingType (a i))
    (ht : Scan.Table Γ (fun i => f i (t i))) :
    ∃ g : ∀ i, (C i).slotFix (a i), Scan.Table Γ (fun i => u i (g i).val) ∧
      ∀ i, ((C i).movingAut (a i)).rangeRestrict (g i) =
        innerAction ((C i).movingAut_full (a i)) (t i) := by
  let v := fun i => (u i).comp ((C i).upperSection (a i)).subtype
  let π := fun i => (C i).upperRead (a i)
  let s := fun i => (C i).upperGenerators (a i)
  let r := fun i => Lifts.preimage (v i) (f i) (π i) (s i) (t i)
  have gen : PermList Γ (fun i => (s i).map ((f i).comp (π i))) := by
    apply Word.congr hf
    intro i
    exact congrArg (Codec.permutation (k i)).list.put
      (List.map_map (l := s i) (f := π i) (g := f i))
  have hr := TopOnly.Columns.pick v f π s h.data.degree hk (h.upperWords a ha) gen t ht
  refine ⟨fun i => (C i).upperFix (a i) (r i),hr,?_⟩
  intro i
  have hv : Function.Injective (v i) :=
    (h.view i).faithful.comp ((C i).upperSection (a i)).subtype_injective
  have e : π i (r i) = t i := by
    apply (Lifts.preimage_spec (v i) (f i) hv (inj i) (π i) (s i) (t i) _).2
    rw [show listGroup (s i) = ⊤ from (C i).upperGenerators_top (a i),
      Subgroup.map_top_of_surjective _ ((C i).upperRead_onto (a i))]
    exact Subgroup.mem_top _
  rw [← e]
  exact Subtype.ext ((C i).movingAut_upper (a i) (r i))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
