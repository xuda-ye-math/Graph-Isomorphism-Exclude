module

public import GIReduce.Auxiliary.SingleExponential.Components.Subfields.Table
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.FieldStab

@[expose] public section

/-!
# A field-fixing subgroup on the original letters

In a parent stabilizer H it is enough to split into cosets of H'. The
action on the finite center field is abelian. The derived subgroup is
therefore available with no choice of a generator of that field.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Derived

open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Operators
open GI.Position.Batches GI.Position.BudgetTest

section Lists

variable {s : ℕ} {H : Type} [Group H] [DecidableEq H]
    (u : H →* Equiv.Perm (Fin s)) (hu : Function.Injective u)
    (l : List H) (hl : listGroup l = ⊤)

/-- A generating list inside H for its commutator subgroup. -/
def gens : List H :=
  NormalList.bracket (RightAction.ofPerm u) (List.finRange s) l l l

include hu hl in
theorem generated : listGroup (gens u l) = commutator H := by
  have hn : (listGroup l).Normal := by rw [hl]; infer_instance
  rw [gens, NormalList.bracket_correct _ _ _ (by simpa using hu) List.mem_finRange hl, hl]
  rfl

omit [DecidableEq H] in
include hu in
theorem index_le : (commutator H).index ≤ 2 ^ (2 * s) := by
  simpa only [Fintype.card_fin] using Escape.derived_index u hu

variable [Finite H]

/-- The component used before the final offset of a movement. -/
def reps (s : ℕ) (l : List H) : List H := by
  classical
  exact Sift.stages (cosets (commutator H)) (QuotientGroup.mk 1) l (2 ^ (2 * s))

omit [DecidableEq H] in
include hu hl in
theorem length_le : (reps s l).length ≤ 2 ^ (2 * s) := by
  classical
  exact (bounded_iff (commutator H) l hl _).mpr (index_le u hu)

omit [DecidableEq H] in
include hu hl in
theorem covers : Covers (commutator H) (reps s l) := by
  classical
  intro g
  let L := commutator H
  have hit : atCoset L g ∈ (reps s l).map (atCoset L) := by
    rw [List.mem_map]
    by_contra miss
    have hbd := (bounded_iff L l hl (2 ^ (2 * s))).mpr (index_le u hu)
    rw [← Sift.reached_card] at hbd
    exact hbd.not_gt (Sift.strict_growth _ _ _ (g := g)
      (hl.symm ▸ Subgroup.mem_top g) (2 ^ (2 * s))
      (mt (Sift.mem_reached _ _ _).mp miss))
  obtain ⟨r, hr, e⟩ := List.mem_map.mp hit
  refine ⟨r, hr, ?_⟩
  simpa only [mul_inv_rev, inv_inv] using L.inv_mem ((cosets_iff L r g).mp e)

end Lists

open SmallRoot

/-- A commutator in any subgroup fixing the base point fixes the field. -/
theorem fixes {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] [∀ i, Finite (C i)]
    [∀ i, IsSimpleRing (C i)] (M : Motion F ρ C) {i : I}
    {H : Subgroup G} (h : H ≤ ρ.stabilizer i) :
    (commutator H).map H.subtype ≤ fieldStab M i := by
  let K := Subalgebra.center F (C i)
  let _ : Field K := centerFieldOfSimple
  let _ : Finite K := Finite.of_injective Subtype.val Subtype.val_injective
  rw [fieldStab_eq]
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨Subgroup.inclusion h g,
    commutator_le_ker_ringEquiv ((centerFieldHom M i).comp (Subgroup.inclusion h)) hg, rfl⟩

end GI.Auxiliary.SingleExponential.Components.Synchronization.Derived
