module

public import GITheory.Position.Batches.Selection.Independent

@[expose] public section

/-!
# Correcting one coordinate of a lift

Select one conjugate label above each kernel. A lift can be corrected on
a new coordinate by an element of J fixing all earlier coordinates. The
subgroup preserving the selected labels is proper.
-/

namespace GI.Position.Batches.Selection.Flag

variable {H : Type*} [Group H] {J : Subgroup H} [J.Normal] (D : Flag J)

structure Roster (as : List H) : Prop where
  cover : ∀ x, ∃ a ∈ as, D.kernel x = D.kernel a
  unique : (as.map D.kernel).Nodup

def hits (as : List H) (a g : H) := ∃ b ∈ as, D.label (a*g) = D.label b

def aligned (as : List H) (g : H) := ∀ a ∈ as, D.hits as a g

def fixes (as : List H) (k : H) := ∀ a ∈ as, D.label (a*k) = D.label a

theorem kernel_mul (a b : H) : D.kernel (a*b) = (action J).act (D.kernel a) b :=
  (action J).act_mul D.K a b

theorem label_mul (a b : H) : D.label (a*b) = (action J).act (D.label a) b :=
  (action J).act_mul D.V a b

theorem internal_hit (a : H) (k : J) (hk : k ∈ D.kernel a) :
    D.label (a*k.val) = D.label a := by
  rw [D.label_mul]
  exact fixed _ k (D.kernel_le_label _ hk)

theorem joint_fixes (as : List H) (k : J) (hk : k ∈ D.joint as) : D.fixes as k.val :=
  fun a ha => D.internal_hit _ _ (D.joint_mem.mp hk a ha)

theorem correction (a b g : H) (he : D.kernel (a*g) = D.kernel b) :
    ∃ k : J, D.label (a*k.val*g) = D.label b := by
  obtain ⟨j,hj⟩ := D.relabel _ ((equivalent D.K _ _).mpr he)
  let k : J := (MulAut.conjNormal (g*b⁻¹)) j⁻¹
  have h : a*k.val*g = ((a*g)*b⁻¹)*j.val⁻¹*b := by
    dsimp only [k]
    rw [MulAut.conjNormal_apply,Subgroup.coe_inv]
    group
  refine ⟨k,?_⟩
  rw [h,D.label_mul,D.label_mul,hj,← D.label_mul,mul_inv_cancel]
  simp [label]

variable [Finite H]

theorem same_kernel {a b : H} (he : D.label a = D.label b) :
    D.kernel a = D.kernel b := by
  have hm := (equivalent D.V _ _).mpr he
  have hl : D.kernel (a*b⁻¹) ≤ D.V :=
    (D.kernel_le_label _).trans ((action J).mem_stabilizer _ _ |>.mp hm).le
  have hk : D.kernel (a*b⁻¹) = D.K :=
    Subgroup.eq_of_le_of_card_ge (D.contained hl) (D.kernel_card _).ge
  exact (equivalent D.K _ _).mp hk

variable {as : List H} (r : D.Roster as)
include r

theorem correct_one (a g : H) (prev : List H) (ha : D.kernel a ∉ prev.map D.kernel) :
    ∃ k : J, D.fixes prev k.val ∧ D.hits as a (k.val*g) := by
  obtain ⟨b,hb,he⟩ := r.cover (a*g)
  obtain ⟨j,hj⟩ := D.correction a b g he
  obtain ⟨k,hk,h⟩ := D.lift_at a prev ha j
  have he' := D.internal_hit a _ h
  rw [Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,D.label_mul,
    RightAction.act_eq_iff,inv_inv,← D.label_mul] at he'
  refine ⟨k,D.joint_fixes _ _ hk,b,hb,?_⟩
  rw [← mul_assoc,D.label_mul,← he',← D.label_mul,hj]

def preserve : Subgroup H where
  carrier := {g | D.aligned as g}
  one_mem' a ha := ⟨a,ha,by rw [mul_one]⟩
  mul_mem' {g h} hg hh a ha := by
    obtain ⟨b,hb,he⟩ := hg a ha
    obtain ⟨c,hc,hf⟩ := hh b hb
    exact ⟨c,hc,by rw [← mul_assoc,D.label_mul,he,← D.label_mul,hf]⟩
  inv_mem' {g} hg a ha := by
    obtain ⟨b,hb,he⟩ := r.cover (a*g⁻¹)
    obtain ⟨c,hc,hf⟩ := hg b hb
    have h : D.kernel a = D.kernel c := by
      rw [← D.same_kernel hf,D.kernel_mul,← he,← D.kernel_mul,inv_mul_cancel_right]
    have e := List.inj_on_of_nodup_map r.unique ha hc h
    subst c
    refine ⟨b,hb,?_⟩
    rw [D.label_mul] at hf
    rw [D.label_mul,← hf,RightAction.act_inv]

theorem preserve_proper : D.preserve r ≠ ⊤ := by
  intro ht
  obtain ⟨a,ha,_⟩ := r.cover 1
  obtain ⟨j,hj⟩ := D.label_moves
  have h (g : H) : ∃ b ∈ as, D.label g = D.label b := by
    have hg : D.aligned as (a⁻¹*g) := show a⁻¹*g ∈ D.preserve r from
      ht.symm ▸ Subgroup.mem_top _
    simpa [hits] using hg a ha
  obtain ⟨b,hb,he⟩ := h 1
  obtain ⟨c,hc,hf⟩ := h j.val
  have eq : D.kernel b = D.kernel c := by
    rw [← D.same_kernel he,← D.same_kernel hf]
    exact ((action J).act_one D.K).trans (unchanged D.K j).symm
  have e := List.inj_on_of_nodup_map r.unique hb hc eq
  subst c
  exact hj (hf.trans (he.symm.trans ((action J).act_one D.V)))

end GI.Position.Batches.Selection.Flag
