module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Algebra
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Kernel
public import GIMachine.Quartic.Affine.LabelStep.Orbit
public import GIMachine.Quartic.Solvable.Selection.Cosets

@[expose] public section

/-!
# Equality in a local quotient from represented permutations

Evaluation of the ambient action gives a prime matrix for the
quotient difference. Two endomorphism products per algebra row
test whether its projected conjugation is the identity.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)


open GI.Vector.Coordinates GI.Position.Batches GI.RAM.First.Affine.Chart

variable [∀ i, Nontrivial (M i).V]
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

include h ha

theorem activeKernel (g : ∀ i, SlotOrbit.Fix (C i).activePerm (a i))
    (hg : Scan.Table Γ (fun i => u i (g i).val)) :
    Num Γ (fun i => bit (g i ∈ (ProjectiveImage.image ((C i).activeMotion (a i))).ker)) := by
  let T := fun i => (M i).action.act (g i).val
  let b := fun i => (C i).activeAlgebra (a i)
  let n := fun i => (b i).length
  let S := fun z : Σ i, Fin (n i) => (b z.1).get z.2
  have he := h.data.evaluate (fun i => (h.view i).faithful) (fun i => (g i).val) hg
  have ht := (h.data.endPack T he.1).liftFin n
  have hb := h.activeAlgebra a ha
  have hs := Elimination.all_rows h.data.endWidth hb
  have H := h.data.liftFin n
  have test := Principal.equal_num (H.endMul (fun z => T z.1) S ht hs)
    (H.endMul S (fun z => T z.1) hs ht)
  have ok : Num (Γ.bindFin n) (fun z => bit (T z.1 * S z = S z * T z.1)) := by
    apply test.congr
    exact fun z => congrArg bit (propext (Principal.LabelStep.row_injective (M z.1)).eq_iff)
  apply (LabelScheme.bit_forall
    (q := fun i j => T i * (b i).get j = (b i).get j * T i) (Elimination.count hb) ok).congr
  exact fun i => congrArg bit (propext ((C i).activeKernel_at (a i) (g i)).symm)

theorem activeMatches : Seed.Matches Γ
    (fun i => cosets (ProjectiveImage.image ((C i).activeMotion (a i))).ker)
    (fun _ => QuotientGroup.mk 1)
    (fun i => (u i).comp (SlotOrbit.Fix (C i).activePerm (a i)).subtype) := by
  intro β Δ e r hr g j hg hj
  have H := h.weaken (e := e) (Δ := Δ) ⟨r,hr⟩
  have hm : Scan.Table Δ (fun z => u (e z) ((g z).val * (j z).val⁻¹)) := by
    have hg' : Scan.Table Δ (fun z => u (e z) (g z).val) := hg
    have hj' : Scan.Table Δ (fun z => u (e z) (j z).val) := hj
    apply Word.congr (hg'.mul (hj'.inv H.data.degree) H.data.degree)
    intro z
    simp only [map_mul,map_inv]
  apply (H.activeKernel (fun z => a (e z)) (ha.weaken (e := e) ⟨r,hr⟩)
    (fun z => g z * (j z)⁻¹) hm).congr
  exact fun z => congrArg bit (propext (cosets_iff _ (g z) (j z)).symm)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

