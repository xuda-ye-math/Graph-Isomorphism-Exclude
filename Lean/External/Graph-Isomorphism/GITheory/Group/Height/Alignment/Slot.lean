module

public import GITheory.Group.Height.Alignment.Quotient

@[expose] public section

/-!
# Individual slots in the expanded restoration quotient

A slot is the quotient image of one patch on the existing independent
cover. Its image group is exactly the local child, with no increase in
mass or order.
-/

namespace GI.Height.Alignment.Schedule

open Function GI.Faithful.Linked Subgroup

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] [Finite G]
    {P : Projection G Q I X} {Φ : ℝ} (s : Schedule P Φ)

noncomputable def slot (i : I) : P.read.ker →* s.Restored :=
  s.quotient.comp (P.read.ker.subtype.comp (P.patch i))

theorem slot_conjugate (g : P.hull) (y : P.read.ker) (i : I) :
    s.slot (P.rows (P.read g) i) (MulAut.conjNormal g y) =
      s.quotient g * s.slot i y * (s.quotient g)⁻¹ := by
  change s.quotient (P.patch _ _).val = _ * s.quotient (P.patch i y).val * _
  rw [P.patch_conj,MulAut.conjNormal_apply,map_mul,map_mul,map_inv]

noncomputable def atRow (i : I) : P.read.ker →* s.links.Child i :=
  (Pi.evalMonoidHom s.links.Child i).comp s.record

theorem record_patch (x : P.read.ker) (i : I) :
    s.record (P.patch i x) i = s.record x i := by
  have he : Copies.rows P (P.patch i x) i = Copies.rows P x i := by
    apply (Copies.patch P i).injective
    rw [Copies.patch_rows,Copies.patch_rows]
    exact Subtype.ext (P.patch_idempotent i x)
  exact congrArg (QuotientGroup.mk' (s.links.removed i)) he

theorem record_other (x : P.read.ker) (i j : I) (h : i ≠ j) :
    s.record (P.patch i x) j = 1 := by
  have he : Copies.rows P (P.patch i x) j = 1 := by
    apply (Copies.patch P j).injective
    rw [Copies.patch_rows,map_one]
    exact Subtype.ext (P.patch_other i j h x)
  exact (congrArg (QuotientGroup.mk' (s.links.removed j)) he).trans (map_one _)

theorem quotient_iff (x : P.read.ker) : s.quotient x.val = 1 ↔ s.record x = 1 := by
  change s.quotient x.val = 1 ↔ x ∈ s.record.ker
  rw [s.record_kernel]
  exact (QuotientGroup.eq_one_iff x.val).trans (s.denominator_iff x)

theorem slot_iff (x : P.read.ker) (i : I) : s.slot i x = 1 ↔ s.record x i = 1 := by
  change s.quotient (P.patch i x).val = 1 ↔ _
  rw [s.quotient_iff]
  constructor
  · exact fun h => (s.record_patch x i).symm.trans (congrFun h i)
  intro h
  funext j
  by_cases he : i = j
  · subst j
    exact (s.record_patch x i).trans h
  exact s.record_other x i j he

theorem slot_separate (x : P.read.ker) : (∀ i, s.slot i x = 1) ↔ s.quotient x.val = 1 := by
  rw [s.quotient_iff,funext_iff]
  exact forall_congr' (s.slot_iff x)

theorem slot_kernel (i : I) : (s.slot i).ker = (s.atRow i).ker :=
  Subgroup.ext fun x => s.slot_iff x i

variable [Finite I]

theorem atRow_onto (i : I) : Surjective (s.atRow i) :=
  (show Surjective (Pi.evalMonoidHom s.links.Child i) from fun v =>
    ⟨Function.update 1 i v,Function.update_self _ _ _⟩).comp s.record_onto

noncomputable def slotEquiv (i : I) : (s.slot i).range ≃* s.links.Child i :=
  (QuotientGroup.quotientKerEquivRange (s.slot i)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (s.slot_kernel i)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (s.atRow_onto i)))

variable [Finite Q] [Finite X]

theorem slot_cost (i : I) (hn : Nontrivial (s.slot i).range) :
    potential (s.slot i).range + 1/64 ≤ Φ := by
  rw [potential.congr (s.slotEquiv i)]
  exact s.child_cost i (s.slotEquiv i).injective.nontrivial

theorem slot_mass (i : I) : mass (s.slot i).range ≤ mass (P.original.Factor i) := by
  rw [mass.congr (s.slotEquiv i)]
  exact s.links.child_mass i

omit [Finite Q] [Finite X] in
theorem slot_card (i : I) : Nat.card (s.slot i).range ≤ Nat.card (P.original.Factor i) := by
  rw [Nat.card_congr (s.slotEquiv i).toEquiv]
  exact Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)

theorem sum_slot_mass [Fintype I] :
    (∑ i, mass (s.slot i).range) ≤ ∑ i, mass (P.original.Factor i) :=
  Finset.sum_le_sum (fun i _ => s.slot_mass i)

end GI.Height.Alignment.Schedule
