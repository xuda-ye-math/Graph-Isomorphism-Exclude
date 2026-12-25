module

public import GITheory.Group.Height.Outer.Geck.Collect.Descent
public import GITheory.Group.Height.Outer.Geck.Weyl.Split

@[expose] public section

/-!
# Faithful affine coordinates on the positive subgroup

If two elements have the same pivot in every positive root direction,
their quotient has no possible first nonzero pivot. The coordinate
map is therefore injective, and vanishing outside one coordinate
characterizes the corresponding root subgroup.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    {k : Type*} [Field k] {s : Specialization K k}
    [Fintype ι] [P.IsReduced] {j : ι}
    {μ ν : M} {g h : Rep b K}

theorem first_nonzero {u : Rep b K} (hu : u ∈ (splitDatum b K).U) (hn : u ≠ 1) :
    ∃ j, b.IsPos j ∧ (frame b K j).read u ≠ 0 ∧ Starts (P.root j) u := by
  refine upper_induction
    (fun y => y ≠ 1 → ∃ j, b.IsPos j ∧ (frame b K j).read y ≠ 0 ∧ Starts (P.root j) y)
    (fun h => (h rfl).elim) ?_ hu hn
  exact fun _ _ j hj ha hl _ _ => ⟨j,hj,ha,hl⟩

theorem upper_ext (hg : g ∈ (splitDatum b K).U) (hh : h ∈ (splitDatum b K).U)
    (he : ∀ j, b.IsPos j → (frame b K j).read g = (frame b K j).read h) : g = h := by
  by_contra hn
  obtain ⟨j,hj,ha,hl⟩ := first_nonzero ((splitDatum b K).U.mul_mem hg
    ((splitDatum b K).U.inv_mem hh)) (mt mul_inv_eq_one.mp hn)
  have hf := hl.mul_read (upper_supported hh) (frame b K j)
  rw [inv_mul_cancel_right,he j hj] at hf
  exact ha (add_right_cancel (hf.symm.trans (zero_add _).symm))

theorem Frame.read_one (C : Frame b K j) : C.read 1 = 0 := by
  rw [← C.element_zero,C.read_element]

theorem root_upper (hj : b.IsPos j) : (frame b K j).root ≤ (splitDatum b K).U := by
  rintro _ ⟨a,rfl⟩
  exact element_upper hj a

def upperMap (b : P.Base) (K : Type*) [Field K] :
    (splitDatum b K).U → {j // b.IsPos j} → K :=
  fun g i => (frame b K i).read g.val

theorem upperMap_injective (b : P.Base) (K : Type*) [Field K] :
    Function.Injective (upperMap b K) := by
  intro x y he
  exact Subtype.ext (upper_ext x.property y.property (fun j hj => congrFun he ⟨j,hj⟩))

theorem upper_card [Finite K] (hi : Nat.card ι ≤ 240) :
    Nat.card (splitDatum b K).U ≤ Nat.card K ^ 240 := by
  have h := Nat.card_le_card_of_injective _ (upperMap_injective b K)
  rw [Nat.card_fun] at h
  exact h.trans (Nat.pow_le_pow_right Nat.card_pos
    ((Nat.card_le_card_of_injective _ (Subtype.val_injective (p := b.IsPos))).trans hi))

def splitCoordinates (s : Coloring b) (K : Type*) [Field K] :
    ((splitWeights s K).reindex (fun i : {i // b.IsPos i} => i.val)).Coordinates
      (splitDatum b K).U where
  get := upperMap b K
  zero u h := Subtype.ext (upper_ext u.property (splitDatum b K).U.one_mem
    (fun i hi => (h ⟨i,hi⟩).trans (frame b K i).read_one.symm))
  le i := root_upper i.property
  line := by
    intro i u
    constructor
    · rintro ⟨a,ha⟩ j hj
      change (frame b K i).element a = u.val at ha
      change (frame b K j).read u.val = 0
      rw [← ha]
      exact (frame b K i).read_other _ (fun he => hj (Subtype.ext he)) a
    intro h
    refine ⟨(frame b K i).read u.val,?_⟩
    apply upper_ext (element_upper i.property _) u.property
    intro j hj
    by_cases he : j = i.val
    · subst j; exact (frame b K i).read_element _
    exact ((frame b K i).read_other _ he _).trans
      (h ⟨j,hj⟩ (fun h' => he (congrArg Subtype.val h'))).symm
  scale := by
    intro d u v he i
    change (frame b K i).read v.val = (rootCharacter b K i d).val * (frame b K i).read u.val
    rw [← he,Frame.read_diagonal s]

end GI.Geck.Bruhat
