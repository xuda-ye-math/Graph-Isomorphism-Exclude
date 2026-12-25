module

public import GIModel.Action

@[expose] public section

/-!
# Right cosets and ternary closure

The specification allows an empty answer. In the nonempty case translating
by the inverse of *any* solution recovers the same subgroup.
-/

namespace GI

variable {G : Type*} [Group G] {S T : Set G} {u v w x : G} {K : Subgroup G}

theorem mem_rightSet : x ∈ RightSet K u ↔ x * u⁻¹ ∈ K := Iff.rfl

@[simp] theorem mem_rightSet_self (K : Subgroup G) (u : G) : u ∈ RightSet K u := by
  rw [mem_rightSet, mul_inv_cancel]
  exact K.one_mem

@[simp] theorem mul_mem_rightSet (x u : G) (K : Subgroup G) :
    x * u ∈ RightSet K u ↔ x ∈ K := by
  rw [mem_rightSet, mul_inv_cancel_right]

theorem rightSet_eq_of_mem (hw : w ∈ RightSet K u) : RightSet K u = RightSet K w := by
  ext x
  change x * u⁻¹ ∈ K ↔ x * w⁻¹ ∈ K
  change w * u⁻¹ ∈ K at hw
  constructor
  · intro hx
    simpa [mul_assoc] using K.mul_mem hx (K.inv_mem hw)
  · intro hx
    simpa [← mul_assoc] using K.mul_mem hx hw

theorem rightSet_eq_iff (A B : Subgroup G) (u v : G) :
    RightSet A u = RightSet B v ↔ A = B ∧ v ∈ RightSet A u := by
  constructor
  · intro h
    have hv : v ∈ RightSet A u := h.symm ▸ mem_rightSet_self B v
    refine ⟨?_, hv⟩
    rw [rightSet_eq_of_mem hv] at h
    ext x
    rw [← mul_mem_rightSet x v A, h, mul_mem_rightSet]
  · rintro ⟨rfl, hv⟩
    exact rightSet_eq_of_mem hv

/-- One witness fixes the representative for an entire intersection. -/
theorem rightSet_inter (A B : Subgroup G) (u v w : G)
    (hw : w ∈ RightSet A u ∩ RightSet B v) :
    RightSet A u ∩ RightSet B v = RightSet (A ⊓ B) w := by
  rw [rightSet_eq_of_mem hw.1, rightSet_eq_of_mem hw.2]
  rfl

theorem rightSet_inter_eq_empty (A B : Subgroup G) (u v : G) :
    RightSet A u ∩ RightSet B v = ∅ ↔
      ¬ ∃ x : G, x * u⁻¹ ∈ A ∧ x * v⁻¹ ∈ B :=
  Set.eq_empty_iff_forall_notMem.trans not_exists.symm

/-- Closure under `g h⁻¹ k` allows both cosets and the empty set. -/
def TernaryClosed (S : Set G) : Prop :=
  ∀ ⦃g h k⦄, g ∈ S → h ∈ S → k ∈ S → g * h⁻¹ * k ∈ S

theorem rightSet_ternary (K : Subgroup G) (u : G) : TernaryClosed (RightSet K u) := by
  intro g h k hg hh hk
  rw [rightSet_eq_of_mem hh] at hg hk ⊢
  rw [mem_rightSet, mul_assoc]
  exact K.mul_mem hg hk

theorem TernaryClosed.inter (hs : TernaryClosed S) (ht : TernaryClosed T) :
    TernaryClosed (S ∩ T) := by
  intro _ _ _ hg hh hk
  exact ⟨hs hg.1 hh.1 hk.1, ht hg.2 hh.2 hk.2⟩

/-- Translation by the inverse of a solution. The carrier is stated as a
preimage to avoid existential witnesses for set multiplication. -/
def translatedSubgroup (hs : TernaryClosed S) (hw : w ∈ S) : Subgroup G where
  carrier := {x | x * w ∈ S}
  one_mem' := by simpa using hw
  mul_mem' {x y} hx hy := by
    change x * w ∈ S at hx
    change y * w ∈ S at hy
    simpa [mul_assoc] using hs hx hw hy
  inv_mem' {x} hx := by
    change x * w ∈ S at hx
    simpa [← mul_assoc] using hs hw hx hw

theorem rightSet_translatedSubgroup (hs : TernaryClosed S) (hw : w ∈ S) :
    RightSet (translatedSubgroup hs hw) w = S := by
  ext x
  change x * w⁻¹ * w ∈ S ↔ x ∈ S
  rw [inv_mul_cancel_right]

theorem ternary_is_rightSet (hs : TernaryClosed S) (hw : w ∈ S) :
    ∃ K : Subgroup G, S = RightSet K w :=
  ⟨translatedSubgroup hs hw, (rightSet_translatedSubgroup hs hw).symm⟩

theorem ternary_iff_cosetAnswer (S : Set G) :
    TernaryClosed S ↔ ∃ a : CosetAnswer G, a.solutions = S := by
  constructor
  · intro hs
    rcases S.eq_empty_or_nonempty with h | ⟨w, hw⟩
    · exact ⟨none, h.symm⟩
    · exact ⟨some (translatedSubgroup hs hw, w), rightSet_translatedSubgroup hs hw⟩
  · rintro ⟨_ | ⟨K, u⟩, rfl⟩
    · intro _ _ _ h
      exact False.elim h
    · exact rightSet_ternary K u

/-- A representative determines a transporter coset for any right action. -/
theorem RightAction.transporter_eq {X : Type*} (ρ : RightAction G X) (i j : X)
    (hw : ρ.act i w = j) : {g | ρ.act i g = j} = RightSet (ρ.stabilizer i) w := by
  subst j
  ext g
  rw [mem_rightSet, RightAction.mem_stabilizer, ρ.act_mul]
  change ρ.act i g = ρ.act i w ↔ _
  exact eq_comm.trans (ρ.act_eq_iff i (ρ.act i g) w)

end GI
