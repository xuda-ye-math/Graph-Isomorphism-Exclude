module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Factors
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Native
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Indices

@[expose] public section

/-!
# Splitting every active perfect chief layer into simple coordinates

The index permutation comes from the chief action on the individual
factors. All other layers retain their original native coordinates.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Coordinates.ChiefSection

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.ActivePerfect)

abbrev powerAction : ProjectiveRight N.powerBase.K (C.activeSeries.M i)
    (Fin (C.nativeDim i.val) → N.powerBase.K) :=
  (C.nativeAction i.val i.property.1).τ.comap (C.activeSeries.model i).symm.toMonoidHom

theorem power_span :
    Submodule.span N.powerBase.K (Set.range fun t => ((C.powerAction i).act t).toLinearMap) =
      ⊤ := by
  let A := C.nativeAction i.val i.property.1
  apply top_unique
  rw [← A.full]
  apply Submodule.span_mono
  rintro _ ⟨t,rfl⟩
  obtain ⟨x,rfl⟩ := (C.activeSeries.model i).symm.surjective t
  exact ⟨x,rfl⟩

theorem power_faithful (t : C.activeSeries.M i)
    (ht : ∃ c : N.powerBase.Kˣ, ∀ v, (C.powerAction i).act t v = (c : N.powerBase.K) • v) :
    t = 1 :=
  (C.activeSeries.model i).symm.map_eq_one_iff.mp
    ((C.nativeAction i.val i.property.1).faithful _ ht)

theorem power_normalized (g : N.G) (t : C.activeSeries.M i) :
    ∃ c : N.powerBase.Kˣ, (C.nativeSystem.lift g i.val).conj ((C.powerAction i).act t).toLinearMap =
      (c : N.powerBase.K) • ((C.powerAction i).act (C.activeSeries.action i g⁻¹ t)).toLinearMap := by
  let e := C.activeSeries.model i
  have h := (C.nativeAction i.val i.property.1).normalized g (e.symm t)
  rw [C.nativeAction_motion] at h
  have he : e.symm (C.activeSeries.action i g⁻¹ t) =
      ChiefSection.conjugation (C.lower i.val).group (C.upper i.val).group g⁻¹ (e.symm t) :=
    e.symm_apply_apply _
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  change _ = (c : N.powerBase.K) •
    ((C.nativeAction i.val i.property.1).τ.act (e.symm (C.activeSeries.action i g⁻¹ t))).toLinearMap
  rw [he]
  exact hc

def simpleFactor (j : Fin (C.activeSeries.r i)) : Power.MatrixFactor (C.powerAction i) j :=
  have : NeZero (C.nativeDim i.val) := ⟨Nat.ne_of_gt ((by decide : 0 < 2).trans_le i.property.1)⟩
  Power.matrix (C.powerAction i) (C.power_span i) j

theorem simpleFactor_moves (g : N.G) (j : Fin (C.activeSeries.r i)) :
    (C.simpleFactor i (Simple.factorPerm (C.activeSeries.action i g) j)).sub.range.map
        (LinearEquiv.conjAlgEquiv N.powerBase.K (C.nativeSystem.lift g i.val)).toAlgHom =
      (C.simpleFactor i j).sub.range := by
  rw [Power.MatrixFactor.range,Power.MatrixFactor.range]
  apply Power.map_component _ (C.activeSeries.action i g⁻¹) _
    (C.nativeSystem.lift g i.val) (C.power_normalized i g)
  rw [map_inv]
  exact (Simple.moves_factorPerm _ _).symm

def refinement : Decompose.Refinement C.nativeSystem
    (fun j : C.activeIndices => j.val.val) (fun b : C.otherSlots => b.val)
    (fun j => Fin (C.activeSeries.r j.val)) where
  inj := fun _ _ h => Subtype.ext (Subtype.ext h)
  keep := Subtype.val_injective
  disjoint j b h := b.property (h ▸ j.val.property)
  cover := C.refine_cover
  τ j := Simple.factorPerm.comp (C.activeSeries.action j.val)
  r j y := (C.simpleFactor j.val y).n
  sub j y := (C.simpleFactor j.val y).sub
  hi j y := (C.simpleFactor j.val y).inj
  hc j y z hyz a b := Power.commute (C.powerAction j.val) y z hyz _ (by
    rw [← (C.simpleFactor j.val y).range]; exact ⟨a,rfl⟩) _ (by
    rw [← (C.simpleFactor j.val z).range]; exact ⟨b,rfl⟩)
  hn j g y := C.simpleFactor_moves j.val g y
  full j := by
    simp only [Power.MatrixFactor.range]
    exact Power.generates (C.powerAction j.val) (C.power_span j.val)

theorem refinement_degree (x : C.activeSlots) :
    2 ≤ C.refinement.dim (.inl x) ∧
      C.refinement.dim (.inl x) ^ 2 ≤ Nat.card (C.activeSeries.slotType x) := by
  rcases x with ⟨j,y⟩
  exact ⟨(C.simpleFactor j.val y).lower (C.power_faithful j.val),
    (C.simpleFactor j.val y).upper⟩

end GI.Vector.Affine.Frame.Chief
