module

public import GIReduce.Bound.Height.AlignedTables.Detection

@[expose] public section

/-!
# Canonical labels for an invariant Boolean equivalence relation

Choose the least representative in the given order. On the set
of labels the action is the induced action. It fixes all unused
names. In particular the number of available names never grows.
-/

namespace GI.Faithful.Linked

structure Names (n : ℕ) where
  same : Fin n → Fin n → Bool
  equiv : Equivalence (fun i j => same i j = true)

namespace Names

variable {n : ℕ} (L : Names n)

def peers (i : Fin n) := Finset.univ.filter (L.same i ·)

def name (i : Fin n) :=
  (L.peers i).min' ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,L.equiv.refl i⟩⟩

theorem related (i : Fin n) : L.same i (L.name i) = true :=
  (Finset.mem_filter.mp (show L.name i ∈ L.peers i from Finset.min'_mem _ _)).2

theorem name_iff (i j : Fin n) : L.name i = L.name j ↔ L.same i j = true := by
  constructor
  · intro h
    exact L.equiv.trans (L.related i) (L.equiv.symm (h.symm ▸ L.related j))
  intro h
  have he : L.peers i = L.peers j := by
    ext k
    simp only [peers,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨L.equiv.trans (L.equiv.symm h),L.equiv.trans h⟩
  unfold name
  congr 1

theorem idempotent (i : Fin n) : L.name (L.name i) = L.name i :=
  (L.name_iff _ _).mpr (L.equiv.symm (L.related i))

variable {G : Type} [Group G] (ρ : G →* Perm n)

def Invariant : Prop :=
  ∀ g i j, L.same i j = true → L.same (ρ g i) (ρ g j) = true

variable {L ρ} (h : L.Invariant ρ)

namespace Invariant

include h

theorem move (g : G) (i : Fin n) :
    L.name (ρ g (L.name i)) = L.name (ρ g i) :=
  (L.name_iff _ _).mpr (h g _ _ (L.equiv.symm (L.related i)))

def action : G →* Perm n where
  toFun g := {
    toFun i := if L.name i = i then L.name (ρ g i) else i
    invFun i := if L.name i = i then L.name (ρ g⁻¹ i) else i
    left_inv i := by
      by_cases hi : L.name i = i
      · simp only [ite_eq_left hi,ite_eq_left (L.idempotent _),h.move]
        rw [map_inv]
        exact ((congrArg L.name ((ρ g).symm_apply_apply i)).trans hi)
      simp only [ite_eq_right hi]
    right_inv i := by
      by_cases hi : L.name i = i
      · simp only [ite_eq_left hi,ite_eq_left (L.idempotent _),h.move]
        rw [map_inv]
        exact ((congrArg L.name ((ρ g).apply_symm_apply i)).trans hi)
      simp only [ite_eq_right hi]
  }
  map_one' := by
    apply Equiv.ext
    intro i
    change (if L.name i = i then L.name (ρ 1 i) else i) = i
    rw [map_one,Equiv.Perm.one_apply]
    split <;> first | assumption | rfl
  map_mul' g t := by
    apply Equiv.ext
    intro i
    rw [Equiv.Perm.mul_apply]
    by_cases hi : L.name i = i
    · simp only [Equiv.coe_fn_mk,ite_eq_left hi,ite_eq_left (L.idempotent _),h.move,
        map_mul,Equiv.Perm.mul_apply]
    simp only [Equiv.coe_fn_mk,ite_eq_right hi]

theorem action_name (g : G) (i : Fin n) :
    h.action g (L.name i) = L.name (ρ g i) := by
  change (if L.name (L.name i) = L.name i then L.name (ρ g (L.name i)) else L.name i) = _
  rw [ite_eq_left (L.idempotent _),h.move]

theorem action_unused (g : G) (i : Fin n) (hi : L.name i ≠ i) :
    h.action g i = i := ite_eq_right hi

theorem action_eq {g t : G} (he : ρ g = ρ t) : h.action g = h.action t := by
  apply Equiv.ext
  intro i
  by_cases hi : L.name i = i
  · rw [← hi,h.action_name,h.action_name,he]
  rw [h.action_unused g i hi,h.action_unused t i hi]

theorem classBound {d : ℕ} (hc : GammaHat d ρ.range) : GammaHat d h.action.range := by
  have hk : ρ.rangeRestrict.ker ≤ h.action.rangeRestrict.ker := by
    intro g hg
    have he : ρ g = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
    exact MonoidHom.mem_ker.mpr (Subtype.ext ((h.action_eq
      (he.trans (map_one ρ).symm)).trans (map_one h.action)))
  obtain ⟨f,hf⟩ := Simple.descend _ ρ.rangeRestrict_surjective _ hk
  apply GammaHat.of_surjective f _ hc
  intro y
  obtain ⟨g,rfl⟩ := h.action.rangeRestrict_surjective y
  exact ⟨_,hf g⟩

end Invariant
end Names
end GI.Faithful.Linked
