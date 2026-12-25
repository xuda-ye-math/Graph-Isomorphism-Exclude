module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Kernel
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Recognition
public import GIMachine.Quartic.Affine.FieldStep.Kernel

@[expose] public section

/-!
# Reading a single factor on the upper subgroup

The image of a word in the chosen simple factor is tested by a matrix
commutation check on its active algebra. The same test compares two
Schreier representatives. No table of the abstract simple group is an
input to the algorithm.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] (C : N.Chief) (i : C.activeSlots)

theorem upper_iff (g k : C.upperSection i) :
    C.upperFix i (g * k⁻¹) ∈ (ProjectiveImage.image (C.activeMotion i)).ker ↔
      (SmallImage.regular (C.upperRead i)).act 1 g = (SmallImage.regular (C.upperRead i)).act 1 k := by
  change C.upperFix i (g * k⁻¹) ∈ (ProjectiveImage.image (C.fixedAction i)).ker ↔
    1 * (C.upperRead i).rangeRestrict g = 1 * (C.upperRead i).rangeRestrict k
  rw [C.fixed_iff,C.movingAut_upper,map_eq_one_iff _ GI.Simple.conj_injective,
    map_mul,map_inv,mul_inv_eq_one,one_mul,one_mul,Subtype.ext_iff]
  rfl

end GI.Vector.Affine.Frame.Chief

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

include h ha

theorem upperMatches : Seed.Matches Γ
    (fun i => SmallImage.regular ((C i).upperRead (a i))) (fun _ => 1)
    (fun i => (u i).comp ((C i).upperSection (a i)).subtype) := by
  intro β Δ e r hr g j hg hj
  have H := h.weaken (e := e) (Δ := Δ) ⟨r,hr⟩
  have hm : Scan.Table Δ (fun z => u (e z) ((g z).val * (j z).val⁻¹)) := by
    have hg' : Scan.Table Δ (fun z => u (e z) (g z).val) := hg
    have hj' : Scan.Table Δ (fun z => u (e z) (j z).val) := hj
    apply Word.congr (hg'.mul (hj'.inv H.data.degree) H.data.degree)
    intro z
    simp only [map_mul,map_inv]
  apply (H.activeKernel (fun z => a (e z)) (ha.weaken (e := e) ⟨r,hr⟩)
    (fun z => (C (e z)).upperFix (a (e z)) (g z * (j z)⁻¹)) hm).congr
  exact fun z => congrArg bit (propext ((C (e z)).upper_iff (a (e z)) (g z) (j z)))

omit [∀ i, Nontrivial (M i).V] in
theorem upperWords : PermList Γ (fun i =>
    ((C i).upperGenerators (a i)).map ((u i).comp ((C i).upperSection (a i)).subtype)) := by
  have hj : Num Γ (fun i => (a i).1.val.val.val) := (h.activeCells a ha).1
  apply Word.congr (h.survey.level (fun i => (a i).1.val.val.succ) (hj.add (Num.const _ 1)))
  intro i
  apply congrArg (Codec.permutation _).list.put
  change ((C i).upper (a i).1.val.val).gens.map (u i) =
    ((C i).upperGenerators (a i)).map (fun g => u i g.val)
  unfold Frame.Chief.upperGenerators GI.FiniteAlgebra.Transport.asMembers
  rw [List.map_map]
  exact (List.attach_map_val (l := ((C i).upper (a i).1.val.val).gens) (f := u i)).symm

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
