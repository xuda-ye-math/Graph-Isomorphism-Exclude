module

public import GITheory.LogSquared.Positions.RankPower

@[expose] public section

/-!
# A transitive representative orbit for a small minimal normal subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
open RightAction
variable {G : Type} [Group G]

private abbrev classOf (x : G) := Group.conjugatesOfSet ({x} : Set G)

private def onClass (x : G) : RightAction G (classOf x) where
  act y g := ⟨g⁻¹ * y.val * g⁻¹⁻¹,Group.conj_mem_conjugatesOfSet y.property⟩
  act_one y := Subtype.ext (by simp)
  act_mul y g h := Subtype.ext (by simp [mul_assoc])

private theorem class_transitive (x : G) : (onClass x).Transitive := by
  have he (y : classOf x) : IsConj x y.val := by
    obtain ⟨a,ha,h⟩ := Group.mem_conjugatesOfSet_iff.mp y.property
    exact (show a = x from ha) ▸ h
  intro y z
  obtain ⟨g,hg⟩ := isConj_iff.mp ((he y).symm.trans (he z))
  exact ⟨g⁻¹,Subtype.ext (by simpa [onClass] using hg)⟩

private theorem class_kernel (x : G) :
    (onClass x).toPerm.ker ≤ centralizer (normalClosure ({x} : Set G)) := by
  rw [normalClosure,centralizer_closure]
  intro g hg
  apply mem_centralizer_iff.mpr
  intro y hy
  have he := ((onClass x).ker_iff_fixed g).mp hg (⟨y,hy⟩ : classOf x)
  have hh : g⁻¹ * y * g = y := by
    simpa [onClass] using congrArg Subtype.val he
  simpa [mul_assoc] using congrArg (g * ·) hh

variable {M : Subgroup G} [M.Normal]

private theorem class_smaller [Finite G] {x : G} (hx : x ∈ M) (hne : x ≠ 1) :
    Nat.card (classOf x) < Nat.card M := by
  change Nat.card (classOf x) < Nat.card (M : Set G)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  refine Set.ncard_lt_ncard ?_
  refine ⟨Group.conjugatesOfSet_subset (Set.singleton_subset_iff.mpr hx),?_⟩
  intro h
  obtain ⟨a,ha,he⟩ := Group.mem_conjugatesOfSet_iff.mp (h M.one_mem)
  obtain rfl : a = x := ha
  exact hne (isConj_one_right.mp he.symm)

variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

theorem orbit_cost [Finite G] (hm : MinimalNormal M) (p : G →* ∀ i, T i)
    (hp : Surjective p) (hZ : centralizer (M : Set G) ≤ p.ker) (main : CFSG)
    {m : ℕ} (hd : 2 ≤ m) (ha : Nat.card M ≤ m^2) : Expense T m := by
  obtain ⟨x,hx,hne⟩ := Set.not_subset.mp (show ¬ M ≤ ⊥ from fun h => hm.nontrivial (bot_unique h))
  change x ≠ 1 at hne
  have hN : normalClosure ({x} : Set G) = M := by
    refine (hm.minimal _ inferInstance
      (normalClosure_le_normal (Set.singleton_subset_iff.mpr hx))).resolve_left ?_
    intro hb
    have he := subset_normalClosure (Set.mem_singleton x)
    rw [hb] at he
    exact hne he
  have hlt := class_smaller hx hne
  have : Nonempty (classOf x) := ⟨x,Group.subset_conjugatesOfSet (Set.mem_singleton x)⟩
  let π := (onClass x).toPerm
  have ht (a b) : ∃ g, π g a = b := by
    obtain ⟨g,hg⟩ := class_transitive x a b
    exact ⟨g⁻¹,by simpa [π,RightAction.toPerm] using hg⟩
  have hk : π.ker ≤ p.ker := (class_kernel x).trans (by rwa [hN])
  have hl := hlt.le.trans ha
  constructor
  · have hr := RankThrough.transitive π main ht p hp hk
    apply (hr.trans (Nat.pow_le_pow_left hl _)).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  exact fun i => le_max_of_le_right ((RankThrough.degree π _ (coord_surjective hp i)
    (fun _ h => congrFun (MonoidHom.mem_ker.mp (hk h)) _)).trans hl)

end RankLayer

end GI.LogSquared.Positions
end

