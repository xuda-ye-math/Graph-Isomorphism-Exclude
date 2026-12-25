module

public import GITheory.Position.Batches.Selection.Invariant
public import GIModel.Action

@[expose] public section

/-!
# A conjugacy class on a single simple quotient

A flag consists of a simple kernel and a proper subgroup strictly above
it. Every automorphism preserving the kernel sends the subgroup to a
conjugate. A Sylow subgroup of the quotient works uniformly. In large
alternating actions a point stabilizer gives a much smaller orbit.
-/

namespace GI.Position.Batches.Selection

variable {G H : Type*} [Group G] [Group H]

structure Flag (G : Type*) [Group G] where
  K : Subgroup G
  V : Subgroup G
  normal : K.Normal
  simple : IsSimpleGroup (G ⧸ K)
  nonabelian : ¬ IsMulCommutative (G ⧸ K)
  above : K < V
  proper : V ≠ ⊤
  stable : ∀ e : MulAut G, K.map e.toMonoidHom = K →
    ∃ j : G, V.map e.toMonoidHom = V.map (MulAut.conj j).toMonoidHom

attribute [instance] Flag.normal Flag.simple

namespace Flag

variable (F : Flag G)

theorem contained {A : Subgroup G} [h : A.Normal] (ha : A ≤ F.V) : A ≤ F.K := by
  let q := QuotientGroup.mk' F.K
  rcases (h.map _ (QuotientGroup.mk'_surjective F.K)).eq_bot_or_eq_top with h' | h'
  · have he := (Subgroup.map_eq_bot_iff _).mp h'
    rwa [QuotientGroup.ker_mk'] at he
  · have ht : F.V.map q = ⊤ := top_unique (h'.symm.le.trans (Subgroup.map_mono ha))
    have hk : q.ker ≤ F.V := (QuotientGroup.ker_mk' _).le.trans F.above.le
    exact False.elim (F.proper ((Subgroup.comap_map_eq_self hk).symm.trans
      (by rw [ht,Subgroup.comap_top])))

theorem not_normal : ¬ F.V.Normal := by
  intro hn
  exact F.above.not_ge (F.contained le_rfl)

variable {J : Subgroup H} [J.Normal]

def action (J : Subgroup H) [J.Normal] : RightAction H (Subgroup J) where
  act A h := A.map (MulAut.conjNormal h⁻¹).toMonoidHom
  act_one A := by rw [inv_one,map_one]; exact A.map_id
  act_mul A g h := by rw [mul_inv_rev,map_mul,Subgroup.map_map]; rfl

theorem internal (A : Subgroup J) (j : J) :
    (action J).act A j.val = A.map (MulAut.conj j⁻¹).toMonoidHom := rfl

theorem fixed (A : Subgroup J) (j : J) (hj : j ∈ A) :
    (action J).act A j.val = A := by
  rw [internal]
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer (A.inv_mem hj))

theorem unchanged (A : Subgroup J) [A.Normal] (j : J) :
    (action J).act A j.val = A := by
  rw [internal]
  exact Subgroup.Normal.map_conj_eq _ _

theorem equivalent (A : Subgroup J) (a b : H) :
    a*b⁻¹ ∈ (action J).stabilizer A ↔ (action J).act A a = (action J).act A b := by
  rw [RightAction.mem_stabilizer,RightAction.act_mul,RightAction.act_eq_iff,inv_inv,eq_comm]

variable (D : Flag J)

def kernel (h : H) := (action J).act D.K h

def label (h : H) := (action J).act D.V h

instance kernel_normal (h : H) : (D.kernel h).Normal :=
  D.normal.map _ (MulAut.conjNormal (H := J) h⁻¹).surjective

def quotient (h : H) : J →* J ⧸ D.K :=
  (QuotientGroup.mk' D.K).comp (MulAut.conjNormal h).toMonoidHom

theorem onto (h : H) : Function.Surjective (D.quotient h) :=
  (QuotientGroup.mk'_surjective _).comp (MulAut.conjNormal h).surjective

theorem ker (h : H) : (D.quotient h).ker = D.kernel h := by
  ext j
  rw [MonoidHom.mem_ker,quotient,MonoidHom.comp_apply,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  change (MulAut.conjNormal h) j ∈ D.K ↔ j ∈ D.K.map (MulAut.conjNormal h⁻¹).toMonoidHom
  rw [map_inv,Subgroup.mem_map_equiv]
  rfl

theorem kernel_le_label (h : H) : D.kernel h ≤ D.label h := Subgroup.map_mono D.above.le

theorem label_moves : ∃ j : J, (action J).act D.V j.val ≠ D.V := by
  by_contra! he
  apply D.not_normal
  rw [Subgroup.normal_iff_map_conj_eq]
  intro j
  have h := he j⁻¹
  rw [internal,inv_inv] at h
  exact h

theorem relabel (g : H) (hg : g ∈ (action J).stabilizer D.K) :
    ∃ j : J, D.label g = D.label j.val := by
  obtain ⟨j,hj⟩ := D.stable (MulAut.conjNormal g⁻¹) hg
  exact ⟨j⁻¹,by unfold label; rw [internal,inv_inv]; exact hj⟩

end Flag
end GI.Position.Batches.Selection
