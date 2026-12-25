module

public import GIReduce.Bound.Height.Control

@[expose] public section

/-!
# The residual formula on full preimages

The cover itself need not satisfy a bound on its composition factors.
In the commutator test the denominator is adjoined, and the simple
maps are tested only if they kill that denominator. Earlier residual
preimages may be used in place of cover residuals in every control
test since their extra elements lie in the current normal subgroup.
-/

namespace GI.Height.Compute

open Service Function Subgroup

variable {G H X : Type} [Group G] [Finite G] [Group H] [Finite H]
    {F : Subgroup G} [F.Normal] (π : G →* H) (hπ : Surjective π)

include hπ in
theorem history (i : ℕ) : (residual i H).comap π = residual i G ⊔ π.ker := by
  rw [← residual.map π hπ,comap_map_eq]

theorem controls_extra {T : Type} [Group T] (p : F →* T) (A K : Subgroup G)
    (hK : K ≤ F) : (∀ g ∈ A ⊔ K, Controls p g) ↔ ∀ g ∈ A, Controls p g := by
  change A ⊔ K ≤ controller p ↔ A ≤ controller p
  exact sup_le_iff.trans (and_iff_left fun _ hg => Controls.of_mem p (hK hg))

namespace Projection

variable {n : ℕ} (y : Projection F n) (f : Fee y.T)
    [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain F X) (s : List F)
    (hs : listGroup s = ⊤)

include hπ hs in
theorem paid_preimage (hK : π.ker ≤ F) (r : ℕ → List G) (j : ℕ)
    (hr : ∀ i ≤ j, listGroup (r i) = (residual i H).comap π) :
    y.paid f D s r j ↔ Paid (j+1) y.p := by
  have hp : 0 < price y.T := price_pos _
  rw [paid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,f.exact_cost,Height.paid_iff]
  simp only [y.check_iff f D s hs]
  rw [controls_iff,hr _ (by omega),history π hπ,controls_extra _ _ _ hK]

end Projection

def Eligible (j : ℕ) (F : Subgroup G) [F.Normal] (z : F) : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (p : F →* T), Surjective p → (π.subgroupMap F).ker ≤ p.ker → Paid j p → p z = 1

include hπ in
theorem preimage_cut [(F.map π).Normal] (j : ℕ) (z : F) :
    π z.val ∈ cut j (F.map π) ↔
      z ∈ commutator F ⊔ (π.subgroupMap F).ker ∧ Eligible π j F z := by
  let q := π.subgroupMap F
  have hq := π.subgroupMap_surjective F
  have he : (commutator (F.map π)).comap q = commutator F ⊔ q.ker := by
    have hm : (commutator F).map q = commutator (F.map π) := by
      rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hq,commutator_def]
    rw [← hm,comap_map_eq]
  change (q z).val ∈ cut j (F.map π) ↔ _
  rw [mem_cut,← he]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro T _ _ _ _ p hp hk ha
    obtain ⟨u,hu⟩ := Simple.descend q hq p hk
    have hu' : Surjective u := by
      intro t
      obtain ⟨a,rfl⟩ := hp t
      exact ⟨q a,hu a⟩
    have he' : u.comp q = p := MonoidHom.ext hu
    exact (hu z).symm.trans (h.2 T u hu' (Paid.descend π hπ (he'.symm ▸ ha)))
  rintro ⟨hd,h⟩
  refine ⟨hd,?_⟩
  intro T _ _ _ _ u hu ha
  exact h T (u.comp q) (hu.comp hq) (fun x hx => MonoidHom.mem_ker.mpr (by
    rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one])) (ha.pull hπ (le_comap_map _ _))

include hπ in
theorem preimage_succ {j : ℕ} (hF : F = (residual j H).comap π) (z : F) :
    z.val ∈ (residual (j+1) H).comap π ↔
      z ∈ commutator F ⊔ (π.subgroupMap F).ker ∧ Eligible π (j+1) F z := by
  have : (F.map π).Normal := (inferInstance : F.Normal).map π hπ
  have he : F.map π = residual j H := by rw [hF,map_comap_eq_self_of_surjective hπ]
  have he' : cut (j+1) (F.map π) = residual (j+1) H := by
    rw [residual.succ]
    congr 1
  rw [← he']
  exact preimage_cut π hπ _ _

end GI.Height.Compute

