module

public import GITheory.Group.Height.Coarse

@[expose] public section

/-!
# The kernel and upper quotient of a proper automorphism projection

The inner part is isomorphic to a proper subgroup of the original
simple group. The local height estimate applies to the image of the outer action.
This avoids requiring solvability of that image.
-/

namespace GI.Height.Giant

open Simple ChiefStep

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (H : Subgroup (MulAut T))

def project : H →* Outer T :=
  (QuotientGroup.mk' (inner T)).comp H.subtype

omit [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem inner_range : (MulAut.conj.subgroupComap H).range = (project H).ker := by
  ext h
  rw [MonoidHom.mem_ker,project,MonoidHom.comp_apply,← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  rintro ⟨g,hg⟩
  have he : MulAut.conj g ∈ H := hg.symm ▸ h.property
  exact ⟨⟨g,he⟩,Subtype.ext hg⟩

noncomputable def innerEquiv :
    H.comap MulAut.conj ≃* (project H).ker :=
  (MonoidHom.ofInjective (MulAut.conj.subgroupComap_injective H conj_injective)).trans
    (MulEquiv.subgroupCongr (inner_range H))

theorem projection (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ho : ¬ 5 ≤ letters T) (ht : ¬ TypeI T) (hm : ¬ inner T ≤ H) :
    height H + 1 ≤ price T ∨
      ∃ (A B : Subgroup H) (_ : A.Normal) (_ : B.Normal),
        Chosen (volume T) A B ∧ ∃ q e : ℕ, Subgroup.derivedSeries A q = ⊥ ∧
          (TypeI (sectionGroup A B) → OuterBudget.Fits (sectionGroup A B) e) ∧
          q + (1 + height (H ⧸ B)) + 1 ≤ price T ∧
          q + (price (sectionGroup A B) + e) + 1 ≤ price T := by
  let K := H.comap MulAut.conj
  let V := (project H).ker
  have hsmall : K ≠ ⊤ := by
    intro h
    apply hm
    rintro _ ⟨g,rfl⟩
    exact (show g ∈ K from h.symm ▸ Subgroup.mem_top g)
  have hl : cutoff ≤ volume T := le_of_not_gt (mt (typeI_other ho).mpr ht)
  have hv : volume V ≤ volume T := (volume.congr (innerEquiv H)).ge.trans (volume.mono K)
  have hi : volume T ≤ 2^20*(volume T-volume V)^2 := by
    rw [← volume.congr (innerEquiv H)]
    exact subgroup_gap main K hsmall ho hl
  obtain ⟨d,hb,hd⟩ := (estimates T).at_volume
    (by have := floor_cutoff.trans hl; omega : CFSG.Scale.floor ≤ volume T) le_rfl
  have hq : At d (H ⧸ V) := (hd (project H).range).equiv
    (QuotientGroup.quotientKerEquivRange (project H)).symm
  rw [price_other ho]
  rcases alternative V hl hv with hc|⟨A,B,ha,hb',h,hle⟩
  · have hx := slack.derived (by have := cutoff_ge.trans hl; omega) hv hb
    have hu := height.le_iff.mpr (At.extension V (coarse_bound estimates V) hq)
    unfold coarse at hu
    exact Or.inl (by omega)
  obtain ⟨q,e,hd',he,he₁,he₂⟩ := h.payment main estimates hl hle hv hi
  have := section_normal (B := B) (U := V)
  have hu := height.le_iff.mpr (At.extension (sectionGroup B V)
    (coarse_bound estimates _) (hq.equiv
      (QuotientGroup.quotientQuotientEquivQuotient B V hle).symm))
  have hv' : volume (sectionGroup B V) ≤ volume T := by
    rw [volume.interval hle] at hv
    omega
  have hx := slack.derived (by have := cutoff_ge.trans hl; omega) hv' hb
  unfold coarse at hu
  exact Or.inr ⟨A,B,ha,hb',h,q,e,hd',he,by omega,he₂⟩

end GI.Height.Giant
