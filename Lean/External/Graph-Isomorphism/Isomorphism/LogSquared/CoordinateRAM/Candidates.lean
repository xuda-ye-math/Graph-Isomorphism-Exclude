module

public import Isomorphism.LogSquared.CoordinateRAM.SmallView
public import GIReduce.LogSquared.Coordinates.FirstLift
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Kernel
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Scan

@[expose] public section

/-! # Recover the ordered transversal with the actual small-quotient cap -/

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

variable (main : ∀ _ : α, GI.CFSG)
    (hp : Num Γ (fun i => (Scales.mk (d i)).P))
    (plain : ∀ i, ¬compress (C i) (a i))

open GI.Position.Batches GI.Vector.Affine

variable [∀ i, Nontrivial (M i).V]

include h ha main hp plain

omit [∀ i, Nontrivial (M i).V] in
theorem candidateCap : Num Γ (fun i => imageCap (C i) (a i)) := by
  have hn := (smallView h a ha main hp plain).1
  have ht : Num Γ (fun i => (table (C i) (a i)).rows.length) := by
    apply hn.congr
    intro i
    rw [CoverTable.length,(C i).moving_card]
  exact Cap.fixed_power ht 20282

theorem candidateList :
    PermList Γ (fun i => (candidates (C i) (a i)).map fun g => u i g.val) := by
  let K := fun i => ((C i).movingAut (a i)).ker
  have hb : ∀ i, (K i).index ≤ imageCap (C i) (a i) := by
    intro i
    unfold K
    rw [Subgroup.index_ker]
    exact image_bound _ _ (main i)
  apply Solvable.Selection.tails_word K
    (fun i => (u i).comp (SlotOrbit.Fix (C i).activePerm (a i)).subtype)
    (fun i => (C i).activeGenerators (a i)) (fun i => (C i).activeTest (a i))
    (fun i => image_test (C i) (a i)) h.data.degree (candidateCap h a ha main hp plain)
    (h.activeGens a ha) hb
  have eq : K = fun i => (ProjectiveImage.image ((C i).activeMotion (a i))).ker := by
    funext i
    ext g
    exact ((C i).fixed_iff (a i) g).symm
  rw [eq]
  intro β Δ e r hr g j hg hj
  exact h.activeMatches a ha Δ e r hr g j hg hj

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
