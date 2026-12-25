module

public import GITheory.Position.Batches.Mixed.Pick.Greedy
public import GITheory.Group.Simple.Conjugation
public import GITheory.Group.Simple.Transitive

@[expose] public section

/-!
# Crossing a size threshold in a transitive simple power

Look at the orbit of a base point under the factors in a subset of
the coordinates. Pass a threshold by adding just one factor. Once the
factor labels, the base point and this one coordinate automorphism are
fixed, translates of the smaller orbit are stable as sets.
-/

noncomputable section
namespace GI.Position.Batches.Mixed.Pick

open GI.Simple

variable {G X ι T : Type} [Group G] [Group T] [Fintype X]

def narrow (A : Finset ι) (f : ι → T) : Prop := ∀ j, j ∉ A → f j = 1

open scoped Classical in
def patch (σ : RightAction (ι → T) X) (x : X) (A : Finset ι) :=
  Finset.univ.filter fun y => ∃ f : ι → T, narrow A f ∧ σ.act x f = y

theorem in_patch (σ : RightAction (ι → T) X) (x y : X) (A : Finset ι) :
    y ∈ patch σ x A ↔ ∃ f : ι → T, narrow A f ∧ σ.act x f = y := by simp [patch]

theorem patch_self (σ : RightAction (ι → T) X) (x : X) (A : Finset ι) :
    x ∈ patch σ x A :=
  (in_patch _ _ _ _).mpr ⟨1,fun _ _ => rfl,σ.act_one _⟩

theorem crossing [Fintype ι] [DecidableEq ι] (σ : RightAction (ι → T) X)
    (h : σ.Transitive) (x : X) {n : ℕ} (hn : 1 < n) (hc : n ≤ Fintype.card X) :
    ∃ (A : Finset ι) (i : ι), i ∉ A ∧ (patch σ x A).card < n ∧
      n ≤ (patch σ x (insert i A)).card := by
  classical
  let sets := Finset.univ.filter fun B : Finset ι => n ≤ (patch σ x B).card
  have hu : patch σ x Finset.univ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨f,rfl⟩ := h x y
    exact (in_patch _ _ _ _).mpr ⟨f,fun j hj => False.elim (hj (Finset.mem_univ j)),rfl⟩
  have hs : sets.Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [hu,Finset.card_univ]⟩⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image sets Finset.card hs
  have he := (Finset.mem_filter.mp hS).2
  obtain ⟨i,hi⟩ : S.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh] at he
    have hempty : patch σ x ∅ ⊆ {x} := by
      intro y hy
      obtain ⟨f,hf,rfl⟩ := (in_patch _ _ _ _).mp hy
      have : f = 1 := funext fun j => hf j (Finset.notMem_empty _)
      rw [this,σ.act_one]
      exact Finset.mem_singleton_self _
    exact hn.not_ge (he.trans ((Finset.card_le_card hempty).trans_eq (Finset.card_singleton _)))
  refine ⟨S.erase i,i,Finset.notMem_erase _ _,?_,by rwa [Finset.insert_erase hi]⟩
  by_contra! hh
  exact (Finset.card_erase_lt_of_mem hi).not_ge
    (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))

variable [IsSimpleGroup T] [Group.IsPerfect T] {M : Subgroup G} [M.Normal]
  (ρ : RightAction G X) (e : M ≃* (ι → T)) (x : X) (i : ι)

def onFactor := (coordinateAut i).comp (fixedMap e)

def locks : Subgroup G :=
  (((ρ.comap (indexPerm e).ker.subtype).comap (onFactor e i).ker.subtype).stabilizer x).map
    ((indexPerm e).ker.subtype.comp (onFactor e i).ker.subtype)

omit [Fintype X] in
theorem locked {g : G} (hg : g ∈ locks ρ e x i) :
    ρ.act x g = x ∧ (∀ f : ι → T, conjugation e g f i = f i) ∧
      (∀ (f : ι → T) j, f j = 1 → conjugation e g f j = 1) := by
  obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hg
  refine ⟨ha,?_,?_⟩
  · intro f
    change (fixedMap e a.val).val f i = f i
    rw [← coordinateAut_eval]
    have h : coordinateAut i (fixedMap e a.val) = 1 := MonoidHom.mem_ker.mp a.property
    rw [h]
    rfl
  · intro f j hj
    change (fixedMap e a.val).val f j = 1
    rw [← coordinateAut_eval,hj,map_one]

theorem lock_index [Finite T] [Finite ι] :
    (locks ρ e x i).index ≤ (Nat.card X * Nat.card (MulAut T)) * (Nat.card ι).factorial := by
  rw [locks,← Subgroup.map_map,Subgroup.index_map_subtype,Subgroup.index_map_subtype,
    Subgroup.index_ker,Subgroup.index_ker,← Nat.card_perm]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Selection.index_stabilizer _ _)
    (Subgroup.card_le_card_group _)) (Subgroup.card_le_card_group _)

theorem patch_stable [DecidableEq ι] {A : Finset ι} (hi : i ∉ A) {u : ι → T}
    (hu : narrow (insert i A) u) :
    Holds ρ (locks ρ e x i)
      ((patch (powerAction ρ e) x A).map ((powerAction ρ e).actEquiv u).toEmbedding) := by
  let σ := powerAction ρ e
  intro g hg z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨f,hf,rfl⟩ := (in_patch σ _ _ A).mp hy
  obtain ⟨he,h₁,h₂⟩ := locked ρ e x i (Subgroup.inv_mem _ hg)
  let v := conjugation e g⁻¹ (f*u) * u⁻¹
  have hv : narrow A v := by
    intro j hj
    change conjugation e g⁻¹ (f*u) j * (u j)⁻¹ = 1
    by_cases hji : j = i
    · subst j
      rw [h₁,Pi.mul_apply,hf _ hi,one_mul,mul_inv_cancel]
    · have h : u j = 1 := hu _ (by simp [hji,hj])
      rw [h₂ _ _ (by rw [Pi.mul_apply,hf _ hj,h,one_mul]),h,inv_one,one_mul]
  refine Finset.mem_map.mpr ⟨_,(in_patch σ x _ A).mpr ⟨v,hv,rfl⟩,?_⟩
  change σ.act (σ.act x v) u = ρ.act (σ.act (σ.act x f) u) g
  rw [← σ.act_mul,← σ.act_mul,show v*u = conjugation e g⁻¹ (f*u) from inv_mul_cancel_right _ _]
  have h := conjugation_intertwines ρ e g⁻¹ x (f*u)
  rw [inv_inv,RightAction.actEquiv_apply,RightAction.actEquiv_apply] at h
  have he' := (ρ.act_eq_iff x x g⁻¹).mp he
  rw [inv_inv] at he'
  rw [he'] at h
  exact h.symm

end GI.Position.Batches.Mixed.Pick
