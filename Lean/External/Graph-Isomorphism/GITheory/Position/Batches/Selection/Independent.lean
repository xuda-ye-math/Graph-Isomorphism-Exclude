module

public import GITheory.Position.Batches.Selection.Flag

@[expose] public section

/-!
# Independence of distinct conjugate simple kernels

Any one quotient is still onto from the common kernel of all the other
quotients. Each new kernel at least halves the common intersection, yet
leaves its abelian composition factors unchanged.
-/

namespace GI.Position.Batches.Selection.Flag

variable {H : Type*} [Group H] {J : Subgroup H} [J.Normal] (D : Flag J)

def joint : List H → Subgroup J
  | [] => ⊤
  | a :: as => D.kernel a ⊓ joint as

instance normal_joint (as : List H) : (D.joint as).Normal := by
  induction as with
  | nil => exact Subgroup.normal_top
  | cons a as ih => rw [joint]; infer_instance

theorem joint_mem {as : List H} {j : J} : j ∈ D.joint as ↔ ∀ a ∈ as, j ∈ D.kernel a := by
  induction as with
  | nil => simp [joint]
  | cons a as ih => rw [joint,Subgroup.mem_inf,List.forall_mem_cons,ih]

theorem kernel_card (a : H) : Nat.card (D.kernel a) = Nat.card D.K :=
  Subgroup.card_map_of_injective (MulAut.conjNormal (H := J) a⁻¹).injective

variable [Finite H]

theorem kernel_eq {a b : H} (h : D.kernel a ≤ D.kernel b) : D.kernel a = D.kernel b :=
  Subgroup.eq_of_le_of_card_ge h (by rw [D.kernel_card,D.kernel_card])

theorem independent (a : H) (as : List H) (ha : D.kernel a ∉ as.map D.kernel) :
    (D.joint as).map (D.quotient a) = ⊤ := by
  have := Simple.perfect_of_nonabelian D.nonabelian
  induction as with
  | nil => exact Subgroup.map_top_of_surjective _ (D.onto a)
  | cons b as ih =>
    rw [List.map_cons,List.mem_cons,not_or] at ha
    rw [joint]
    refine Simple.map_inf _ _ _ ?_ (ih ha.2)
    rw [← D.ker]
    exact Simple.map_ker_eq_top _ (D.onto a) _ (by
      rw [D.ker,D.ker]
      exact fun h => ha.1 (D.kernel_eq h).symm)

theorem lift_at (a : H) (as : List H) (ha : D.kernel a ∉ as.map D.kernel) (j : J) :
    ∃ k ∈ D.joint as, k * j⁻¹ ∈ D.kernel a := by
  obtain ⟨k,hk,he⟩ := Subgroup.mem_map.mp
    ((D.independent a as ha).symm ▸ (Subgroup.mem_top (D.quotient a j)) :
      D.quotient a j ∈ (D.joint as).map (D.quotient a))
  refine ⟨k,hk,?_⟩
  rw [← D.ker,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]

theorem number (as : List H) (hn : (as.map D.kernel).Nodup) :
    2^as.length * Nat.card (D.joint as) ≤ Nat.card J := by
  induction as with
  | nil => simp [joint]
  | cons a as ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    have hlt : D.joint (a::as) < D.joint as := by
      rw [joint]
      apply lt_of_le_not_ge inf_le_right
      intro he
      have hm : (D.joint as).map (D.quotient a) = ⊥ :=
        (Subgroup.map_eq_bot_iff _).mpr (by rw [D.ker]; exact he.trans inf_le_left)
      exact top_ne_bot ((D.independent a as hn.1).symm.trans hm)
    rw [List.length_cons,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (subgroup_doubles hlt)).trans (ih hn.2)

theorem abelian_at (a : H) (C : Subgroup J) [hc : C.Normal] :
    abelianOrder C = abelianOrder (D.kernel a ⊓ C : Subgroup J) := by
  have hm : abelianOrder (C.map (D.quotient a)) = 1 := by
    rcases (hc.map _ (D.onto a)).eq_bot_or_eq_top with h | h
    · rw [h, abelianOrder.of_subsingleton]
    · rw [h,abelianOrder.congr Subgroup.topEquiv,abelianOrder.of_simple _ D.nonabelian]
  rw [abelianOrder.surjection _ ((D.quotient a).subgroupMap_surjective C),hm,mul_one,
    Subgroup.ker_subgroupMap,D.ker,abelianOrder.congr
      (((D.kernel a).subgroupOf C).equivMapOfInjective _ C.subtype_injective),
    Subgroup.subgroupOf_map_subtype]

theorem abelian_joint (as : List H) : abelianOrder J = abelianOrder (D.joint as) := by
  induction as with
  | nil => exact (abelianOrder.congr Subgroup.topEquiv).symm
  | cons a as ih => exact ih.trans (D.abelian_at a _)

end GI.Position.Batches.Selection.Flag
