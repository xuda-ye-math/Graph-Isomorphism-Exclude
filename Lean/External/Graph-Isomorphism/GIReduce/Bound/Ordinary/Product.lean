module

public import GIReduce.Bound.Ordinary.Frame

@[expose] public section

/-!
# The kernel denoted by a frame is a direct product

The lifting laws supply every single-coordinate vector. A finite
support argument proves surjectivity. The joint kernel is precisely
the old denominator, so the product decomposition concerns the
represented kernel even with a nontrivial permutation cover.
-/

namespace GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j : Internal d} (F : Frame j)

abbrev Parts := (a : Fin F.m) → F.Part a

def project : F.kernel →* j.cover.denote := j.cover.project.comp F.kernel.subtype

def components : F.kernel →* F.Parts :=
  MonoidHom.pi fun a => (F.factor a).rangeRestrict

theorem single (a : Fin F.m) (u : F.Part a) :
    (Pi.mulSingle a u : F.Parts) ∈ F.components.range := by
  obtain ⟨_,k,rfl⟩ := u
  refine ⟨F.lift a k,?_⟩
  funext b
  by_cases h : b = a
  · subst b
    rw [Pi.mulSingle_eq_same]
    exact Subtype.ext (F.same a k)
  rw [Pi.mulSingle_eq_of_ne h]
  exact Subtype.ext (F.different a b (Ne.symm h) k)

theorem supported (l : List (Fin F.m)) (v : F.Parts) (hv : ∀ i, i ∉ l → v i = 1) :
    v ∈ F.components.range := by
  induction l generalizing v with
  | nil =>
    have he : v = 1 := funext fun i => hv i List.not_mem_nil
    rw [he]
    exact Subgroup.one_mem _
  | cons a l ih =>
    let z := (Pi.mulSingle a (v a) : F.Parts)
    have hz : z ∈ F.components.range := F.single a _
    have hh : z⁻¹ * v ∈ F.components.range := by
      apply ih
      intro i hi
      by_cases h : i = a
      · subst i
        simp [z]
      simp [z,Pi.mulSingle_eq_of_ne h,hv i (by simp [h,hi])]
    simpa only [mul_inv_cancel_left] using F.components.range.mul_mem hz hh

theorem components_surjective : Function.Surjective F.components :=
  fun v => F.supported (List.finRange F.m) v fun i hi => (hi (List.mem_finRange i)).elim

theorem components_one (k : F.kernel) : F.components k = 1 ↔ F.project k = 1 := by
  change F.components k = 1 ↔ j.cover.project k.val = 1
  rw [← F.separate]
  constructor
  · intro h a
    exact congrArg (fun v : F.Parts => (v a).val) h
  · intro h
    exact funext fun a => Subtype.ext (h a)

theorem ker_eq : F.project.ker = F.components.ker :=
  Subgroup.ext fun k => (F.components_one k).symm

theorem components_eq (k l : F.kernel) :
    F.components k = F.components l ↔ F.project k = F.project l := by
  rw [← mul_inv_eq_one,← mul_inv_eq_one (a := F.project k),← map_inv,← map_mul,
    ← map_inv,← map_mul,F.components_one]

noncomputable def product : F.project.range ≃* F.Parts :=
  (QuotientGroup.quotientKerEquivRange F.project).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq F.ker_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective F.components F.components_surjective))

theorem product_card : Nat.card F.project.range = ∏ a, Nat.card (F.Part a) := by
  rw [Nat.card_congr F.product.toEquiv,Nat.card_pi]

theorem kernel_card : Nat.card F.project.ker = Nat.card j.cover.denominator := by
  have h : F.project.ker = j.cover.denominator.subgroupOf F.kernel := by
    exact congrArg (fun D : Subgroup j.cover.group => D.subgroupOf F.kernel) j.cover.ker_project
  rw [h]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe F.full).toEquiv

theorem order : Nat.card j.cover.denote =
    (∏ a, Nat.card (F.Part a)) * Nat.card (j.cover.group ⧸ F.kernel) := by
  have hp : Nat.card F.kernel =
      Nat.card j.cover.denominator * ∏ a, Nat.card (F.Part a) := by
    rw [← F.kernel_card,← F.product_card,
      ← Nat.card_congr (QuotientGroup.quotientKerEquivRange F.project).toEquiv,
      ← Subgroup.index_eq_card, Subgroup.card_mul_index]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := j.cover.denominator))
  rw [j.cover.order,← Nat.mul_assoc,← hp,← Subgroup.index_eq_card,Subgroup.card_mul_index]

end GI.Faithful.Ordinary.Frame
