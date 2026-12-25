module

public import GIReduce.Bound.Height.Meeting.Request

@[expose] public section

/-!
# Reading the common residual quotient on the numbered cover

The ordinary frame uses the same permutations as the original
alignment. The interpretation of a slot now factors through the
actual row residual prescribed for the common comparison.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Cuts

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} [DecidableEq G] (T : x.Cuts)

abbrev numberedCover :=
  x.enlargement.withKernel T.quotient T.relations T.kernel_eq

theorem full_kernel : T.numberedCover.denominator ≤ x.readTop.ker := by
  intro g hg
  exact T.denominator_le ((QuotientGroup.eq_one_iff (x.enlargement.equiv.symm g)).mp hg)

def view : T.numberedCover.denote →* T.Target :=
  QuotientGroup.kerLift (x.enlargement.readMap T.quotient)

theorem view_injective : Function.Injective T.view := QuotientGroup.kerLift_injective _

theorem view_project (g : x.Carrier) :
    T.view (T.numberedCover.project g) = T.quotient (x.enlargement.equiv.symm g) := rfl

theorem view_kernel (g : x.readTop.ker) :
    T.view (T.numberedCover.project g.val) = T.quotient (x.unpack g).val := rfl

theorem view_one (y : T.numberedCover.denote) : T.view y = 1 ↔ y = 1 := by
  rw [← T.view.map_one]
  exact T.view_injective.eq_iff

def factor (a : x.Slots) : x.readTop.ker →* T.numberedCover.denote :=
  T.numberedCover.project.comp (x.readTop.ker.subtype.comp (x.lifted a))

theorem factor_eval (a : x.Slots) (g : x.readTop.ker) :
    T.view (T.factor a g) = T.quotient (x.restrict a (x.unpack g)).val := by
  change T.view (T.numberedCover.project (x.lifted a g).val) = _
  rw [T.view_kernel,x.lifted_eval]

theorem factor_slot (a : x.active) (g : x.readTop.ker) :
    T.view (T.factor (.inl a) g) = T.slot a.val (x.unpack g) :=
  T.factor_eval _ _

theorem factor_dummy (a : Fin 1) (g : x.readTop.ker) : T.factor (.inr a) g = 1 := by
  rw [← T.view_one,T.factor_eval]
  exact T.quotient.map_one

theorem factor_same (a : x.Slots) (g : x.readTop.ker) :
    T.factor a (x.lifted a g) = T.factor a g := by
  apply T.view_injective
  rw [T.factor_eval,T.factor_eval,x.lifted_eval]
  cases a with
  | inl i =>
    exact congrArg (fun y : x.P.read.ker => T.quotient y.val)
      (x.P.patch_idempotent i.val _)
  | inr i => rfl

theorem factor_other (a b : x.Slots) (h : a ≠ b) (g : x.readTop.ker) :
    T.factor b (x.lifted a g) = 1 := by
  rw [← T.view_one,T.factor_eval,x.lifted_eval,x.restrict_other a b h,Subgroup.coe_one,map_one]

omit [DecidableEq G] in
theorem outside (i : Fin k) (hi : i ∉ x.active) (g : x.P.read.ker) :
    T.slot i g = 1 := by
  change T.quotient (x.P.patch i g).val = 1
  rw [(x.P.patch_one i g).mpr (fun t ht => (hi ((x.active_iff _).mpr ⟨t,ht⟩)).elim),
    Subgroup.coe_one,map_one]

theorem factor_separate (g : x.readTop.ker) :
    (∀ a, T.factor a g = 1) ↔ T.numberedCover.project g.val = 1 := by
  rw [← T.view_one,T.view_kernel,← T.slot_separate]
  constructor
  · intro h i
    by_cases hi : i ∈ x.active
    · rw [← T.factor_slot ⟨i,hi⟩,h,map_one]
    exact T.outside i hi _
  rintro h (i|i)
  · rw [← T.view_one,T.factor_slot,h]
  exact T.factor_dummy i g

theorem factor_pointwise (a : x.Slots) (g : x.readTop.ker)
    (h : ∀ y, x.owner y = x.numbering a → g.val.val y = y) :
    T.factor a g = 1 := by
  cases a with
  | inr i => exact T.factor_dummy _ _
  | inl i =>
    have he : x.P.patch i.val (x.unpack g) = 1 := by
      apply (x.P.patch_one _ _).mpr
      intro t ht
      have hh := h (finSumFinEquiv (.inr t)) (by
        rw [x.owner_point]
        exact congrArg (x.numbering ∘ Sum.inl) (Subtype.ext ht))
      rw [x.action_eval,Sum.map_inr] at hh
      exact Sum.inr.inj (finSumFinEquiv.injective hh)
    rw [← T.view_one,T.factor_slot]
    change T.quotient (x.P.patch i.val (x.unpack g)).val = 1
    rw [he,Subgroup.coe_one,map_one]

end GI.Faithful.Linked.Presented.Cuts
