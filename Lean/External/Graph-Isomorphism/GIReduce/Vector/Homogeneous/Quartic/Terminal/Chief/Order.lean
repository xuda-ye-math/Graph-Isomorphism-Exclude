module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Order
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# Active chief sections of the linear image

An element invisible on the vectors acts by a scalar on each native
slot. The projective action of an active chief section is faithful.
Consequently its quotient map descends through the linear image, and
the whole invisible subgroup fixes the simple factor indices.
-/

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Bound.CurrentTop GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

theorem invisible_end {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V) {g : G} (h : ∀ v, ρ.act g v = v) (a : Module.End F V) :
    ρ.onEnd.act g a = a := by
  have he : ρ.equiv g = LinearEquiv.refl F V := LinearEquiv.ext h
  rw [ρ.onEnd_eq,he]
  rfl

theorem invisible_lower (i : Fin C.n) (ha : 2 ≤ C.nativeDim i)
    (u : (C.upper i).group) (hu : u.val ∈ N.action.left.ker) : u.val ∈ (C.lower i).group := by
  let A := C.nativeAction i ha
  have h : u.val ∈ A.σ.conjugation.left.ker := by
    apply (ChiefSection.in_kernel A.σ u.val).mpr
    intro a
    apply C.native_injective i
    rw [A.implements]
    exact invisible_end N.powerBase.representation ((N.action.left_eq_one _).mp hu) _
  obtain ⟨c,hc⟩ := (ChiefSection.in_kernel_iff A.σ _).mp h
  obtain ⟨b,hb⟩ := A.agrees u
  apply (ChiefSection.project_kernel (C.lower i).group (C.upper i).group u).mp
  refine A.faithful _ ⟨b*c,fun x => ?_⟩
  rw [hb,hc,Units.val_mul,mul_smul]

theorem relative_projection (i : C.ActivePerfect) :
    (N.action.left.rangeRestrict.comp (C.activeSeries.upper i).subtype).ker ≤
      (C.activeSeries.project i).ker := by
  intro u hu
  apply (C.activeSeries.project_ker i u).mpr
  exact C.invisible_lower i.val i.property.1 u (congrArg Subtype.val (MonoidHom.mem_ker.mp hu))

theorem relative_slot_section (x : C.activeSlots) :
    IsSection N.action.left.range (C.activeSeries.slotType x) := by
  rcases x with ⟨j,y⟩
  let f : C.activeSeries.M j.val →* C.activeSeries.T j.val :=
    MonoidHom.mk' (fun t => t y) (fun _ _ => rfl)
  obtain ⟨q,hq,_⟩ := Simple.descend_range _ _ (C.activeSeries.onto j.val)
    (C.relative_projection j.val)
  refine ⟨_,f.comp q,?_⟩
  intro t
  obtain ⟨u,hu⟩ := hq (fun _ => t)
  exact ⟨u,congrArg f hu⟩

theorem invisible_active (i : C.ActivePerfect) :
    N.action.left.ker ≤ (C.activeSeries.action i).ker := by
  intro g hg
  let S := C.activeSeries
  let _ := ChiefStep.section_normal (B := S.lower i) (U := S.upper i)
  change QuotientGroup.mk' (S.lower i) g ∈ (Simple.conjugation (S.model i)).ker
  rw [Simple.conjugation_kernel,Subgroup.mem_centralizer_iff]
  rintro _ ⟨u,hu,rfl⟩
  let w : S.upper i := ⟨g*u*g⁻¹*u⁻¹,(S.upper i).mul_mem
    (Subgroup.Normal.conj_mem _ hu g) ((S.upper i).inv_mem hu)⟩
  have hw : w.val ∈ N.action.left.ker := by
    change N.action.left (g*u*g⁻¹*u⁻¹) = 1
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,MonoidHom.mem_ker.mp hg,inv_one,
      one_mul,mul_one,mul_inv_cancel]
  have h := (QuotientGroup.eq_one_iff w.val).mpr
    (show w.val ∈ S.lower i from C.invisible_lower i.val i.property.1 w hw)
  change QuotientGroup.mk' (S.lower i) (g*u*g⁻¹*u⁻¹) = 1 at h
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at h
  exact h.symm

theorem invisible_perm : N.action.left.ker ≤ C.activePerm.ker := by
  intro g hg
  refine Equiv.Perm.ext ?_
  rintro ⟨j,y⟩
  change (⟨j,Simple.factorPerm (C.activeSeries.action j.val g) y⟩ : C.activeSlots) = ⟨j,y⟩
  rw [MonoidHom.mem_ker.mp (C.invisible_active j.val hg),map_one,Equiv.Perm.one_apply]

theorem relative_order [Nontrivial N.V] (E : Type) [Field E] [Algebra N.powerBase.K E]
    (main : GI.CFSG.Factors) (x : C.activeSlots) :
    Nat.card (ProjectiveImage.image ((Join.moving (π := C.activePerm)
      (C.refined E)).slotAction x)).range ≤ 2 ^ (20282 * eta d) :=
  (Join.Quartic.order_le (π := C.activePerm) C.refinement.system E x).trans
    ((C.native_order x).trans (factor_aut_order main
      (N.bounded.2 _ (C.relative_slot_section x)) le_rfl))

end GI.Vector.Affine.Frame.Chief
