module

public import GIReduce.Bound.Ordinary.Enlarge.Slots

@[expose] public section

/-!
# Independently lifted projections in the numbered cover

Restrict a kernel element to one row before returning to the
permutation cover. All lifts on the extra top slot are trivial.
The quotient image of a lift detects the corresponding restoration
coordinate, even when the supported denominator is nontrivial.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

def restrict : x.Slots → x.P.read.ker →* x.P.read.ker :=
  Sum.elim (fun i : x.active => x.P.patch i.val) (fun _ => 1)

def lifted (a : x.Slots) : x.readTop.ker →* x.readTop.ker :=
  x.unpack.symm.toMonoidHom.comp ((x.restrict a).comp x.unpack.toMonoidHom)

def factor (a : x.Slots) : x.readTop.ker →* x.numberedCover.denote :=
  x.numberedCover.project.comp (x.readTop.ker.subtype.comp (x.lifted a))

theorem lifted_eval (a : x.Slots) (g : x.readTop.ker) :
    x.unpack (x.lifted a g) = x.restrict a (x.unpack g) :=
  x.unpack.apply_symm_apply _

theorem factor_eval (a : x.Slots) (g : x.readTop.ker) :
    x.view (x.factor a g) = x.P.quotient (x.restrict a (x.unpack g)).val := by
  change x.view (x.numberedCover.project (x.lifted a g).val) = _
  rw [x.view_kernel,x.lifted_eval]

theorem factor_slot (a : x.active) (g : x.readTop.ker) :
    x.view (x.factor (.inl a) g) = x.P.slot a.val (x.unpack g) :=
  x.factor_eval _ _

theorem factor_dummy (a : Fin 1) (g : x.readTop.ker) : x.factor (.inr a) g = 1 := by
  rw [← x.view_one,x.factor_eval]
  exact x.P.quotient.map_one

theorem factor_same (a : x.Slots) (g : x.readTop.ker) :
    x.factor a (x.lifted a g) = x.factor a g := by
  apply x.view_injective
  rw [x.factor_eval,x.factor_eval,x.lifted_eval]
  cases a with
  | inl i =>
    exact congrArg (fun y : x.P.read.ker => x.P.quotient y.val) (x.P.patch_idempotent i.val _)
  | inr i => rfl

theorem restrict_other (a b : x.Slots) (h : a ≠ b) (g : x.P.read.ker) :
    x.restrict b (x.restrict a g) = 1 := by
  cases b with
  | inr j => rfl
  | inl j =>
    cases a with
    | inr i => exact map_one (x.P.patch j.val)
    | inl i => exact x.P.patch_other i.val j.val (fun he => h (congrArg Sum.inl (Subtype.ext he))) g

theorem factor_other (a b : x.Slots) (h : a ≠ b) (g : x.readTop.ker) :
    x.factor b (x.lifted a g) = 1 := by
  rw [← x.view_one,x.factor_eval,x.lifted_eval,x.restrict_other a b h,Subgroup.coe_one,map_one]

theorem outside (i : Fin k) (hi : i ∉ x.active) (g : x.P.read.ker) :
    x.P.slot i g = 1 := by
  change x.P.quotient (x.P.patch i g).val = 1
  rw [(x.P.patch_one i g).mpr (fun t ht => (hi ((x.active_iff _).mpr ⟨t,ht⟩)).elim),
    Subgroup.coe_one,map_one]

theorem factor_separate (g : x.readTop.ker) :
    (∀ a, x.factor a g = 1) ↔ x.numberedCover.project g.val = 1 := by
  rw [← x.view_one,x.view_kernel,← x.P.slot_separate]
  constructor
  · intro h i
    by_cases hi : i ∈ x.active
    · rw [← x.factor_slot ⟨i,hi⟩,h,map_one]
    exact x.outside i hi _
  rintro h (i|i)
  · rw [← x.view_one,x.factor_slot,h]
  exact x.factor_dummy i g

theorem factor_pointwise (a : x.Slots) (g : x.readTop.ker)
    (h : ∀ y, x.owner y = x.numbering a → g.val.val y = y) :
    x.factor a g = 1 := by
  cases a with
  | inr i => exact x.factor_dummy _ _
  | inl i =>
    have he : x.P.patch i.val (x.unpack g) = 1 := by
      apply (x.P.patch_one _ _).mpr
      intro t ht
      have hh := h (finSumFinEquiv (.inr t)) (by
        rw [x.owner_point]
        exact congrArg (x.numbering ∘ Sum.inl) (Subtype.ext ht))
      rw [x.action_eval,Sum.map_inr] at hh
      exact Sum.inr.inj (finSumFinEquiv.injective hh)
    rw [← x.view_one,x.factor_slot]
    change x.P.quotient (x.P.patch i.val (x.unpack g)).val = 1
    rw [he,Subgroup.coe_one,map_one]

end GI.Faithful.Linked.Presented
