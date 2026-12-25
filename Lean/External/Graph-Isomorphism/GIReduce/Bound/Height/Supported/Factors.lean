module

public import GIReduce.Bound.Height.Supported.Restore
public import GITheory.Group.Height.Alignment.Slot

@[expose] public section

/-!
# Reading supported quotient factors on the numbered cover

The same lifts restrict a kernel element to one row before
quotienting. They are idempotent on their own row and trivial on
every other row. Their quotient images detect exactly the supported
denominator.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Late

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {Φ : ℝ} (L : x.Late Φ)

abbrev numberedCover :=
  x.enlargement.withKernel L.schedule.quotient L.relations L.kernel_eq

theorem full_kernel : L.numberedCover.denominator ≤ x.readTop.ker := by
  intro g hg
  exact L.schedule.denominator_le ((QuotientGroup.eq_one_iff (x.enlargement.equiv.symm g)).mp hg)

def view : L.numberedCover.denote →* L.schedule.Restored :=
  QuotientGroup.kerLift (x.enlargement.readMap L.schedule.quotient)

theorem view_injective : Function.Injective L.view := QuotientGroup.kerLift_injective _

theorem view_project (g : x.Carrier) :
    L.view (L.numberedCover.project g) = L.schedule.quotient (x.enlargement.equiv.symm g) := rfl

theorem view_kernel (g : x.readTop.ker) :
    L.view (L.numberedCover.project g.val) = L.schedule.quotient (x.unpack g).val := rfl

theorem view_one (y : L.numberedCover.denote) : L.view y = 1 ↔ y = 1 := by
  rw [← L.view.map_one]
  exact L.view_injective.eq_iff

def factor (a : x.Slots) : x.readTop.ker →* L.numberedCover.denote :=
  L.numberedCover.project.comp (x.readTop.ker.subtype.comp (x.lifted a))

theorem factor_eval (a : x.Slots) (g : x.readTop.ker) :
    L.view (L.factor a g) = L.schedule.quotient (x.restrict a (x.unpack g)).val := by
  change L.view (L.numberedCover.project (x.lifted a g).val) = _
  rw [L.view_kernel,x.lifted_eval]

theorem factor_slot (a : x.active) (g : x.readTop.ker) :
    L.view (L.factor (.inl a) g) = L.schedule.slot a.val (x.unpack g) :=
  L.factor_eval _ _

theorem factor_dummy (a : Fin 1) (g : x.readTop.ker) : L.factor (.inr a) g = 1 := by
  rw [← L.view_one,L.factor_eval]
  exact L.schedule.quotient.map_one

theorem factor_same (a : x.Slots) (g : x.readTop.ker) :
    L.factor a (x.lifted a g) = L.factor a g := by
  apply L.view_injective
  rw [L.factor_eval,L.factor_eval,x.lifted_eval]
  cases a with
  | inl i =>
    exact congrArg (fun y : x.P.read.ker => L.schedule.quotient y.val)
      (x.P.patch_idempotent i.val _)
  | inr i => rfl

theorem factor_other (a b : x.Slots) (h : a ≠ b) (g : x.readTop.ker) :
    L.factor b (x.lifted a g) = 1 := by
  rw [← L.view_one,L.factor_eval,x.lifted_eval,x.restrict_other a b h,Subgroup.coe_one,map_one]

theorem outside (i : Fin k) (hi : i ∉ x.active) (g : x.P.read.ker) :
    L.schedule.slot i g = 1 := by
  change L.schedule.quotient (x.P.patch i g).val = 1
  rw [(x.P.patch_one i g).mpr (fun t ht => (hi ((x.active_iff _).mpr ⟨t,ht⟩)).elim),
    Subgroup.coe_one,map_one]

theorem factor_separate (g : x.readTop.ker) :
    (∀ a, L.factor a g = 1) ↔ L.numberedCover.project g.val = 1 := by
  rw [← L.view_one,L.view_kernel,← L.schedule.slot_separate]
  constructor
  · intro h i
    by_cases hi : i ∈ x.active
    · rw [← L.factor_slot ⟨i,hi⟩,h,map_one]
    exact L.outside i hi _
  rintro h (i|i)
  · rw [← L.view_one,L.factor_slot,h]
  exact L.factor_dummy i g

theorem factor_pointwise (a : x.Slots) (g : x.readTop.ker)
    (h : ∀ y, x.owner y = x.numbering a → g.val.val y = y) :
    L.factor a g = 1 := by
  cases a with
  | inr i => exact L.factor_dummy _ _
  | inl i =>
    have he : x.P.patch i.val (x.unpack g) = 1 := by
      apply (x.P.patch_one _ _).mpr
      intro t ht
      have hh := h (finSumFinEquiv (.inr t)) (by
        rw [x.owner_point]
        exact congrArg (x.numbering ∘ Sum.inl) (Subtype.ext ht))
      rw [x.action_eval,Sum.map_inr] at hh
      exact Sum.inr.inj (finSumFinEquiv.injective hh)
    rw [← L.view_one,L.factor_slot]
    change L.schedule.quotient (x.P.patch i.val (x.unpack g)).val = 1
    rw [he,Subgroup.coe_one,map_one]

end GI.Faithful.Linked.Presented.Late
