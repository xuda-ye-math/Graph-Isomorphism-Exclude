module

public import GITheory.Vector.Source.Transitive.Products
public import GITheory.Group.Affine.Regular

@[expose] public section

/-!
# A smaller conjugacy class in the abelian case

Every nonidentity element of a minimal normal subgroup normally
generates it. Conjugation on its class therefore has kernel exactly
the centralizer of the subgroup. In the abelian primitive case this
is the regular subgroup itself, and the class misses the identity.
-/

namespace GI.Vector.Source

open RightAction Subgroup

variable {G X : Type} [Group G]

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

theorem abelian [Finite G] [Finite X] [IsMulCommutative M]
    {ρ : RightAction G X} (h : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    (hm : MinimalNormal M) {c : ℕ} (ih : Smaller (Nat.card X) c)
    {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (f : G →* ∀ i, T i) (hs : Function.Surjective f) (hk : M ≤ f.ker) :
    ∏ i, Simple.minIndex (T i) ≤ Nat.card X ^ (2*c) := by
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
  rw [h.abelian_card hf hm.nontrivial] at hlt
  have : Nonempty (classOf x) := ⟨x,Group.subset_conjugatesOfSet (Set.mem_singleton x)⟩
  apply le_trans _ (Nat.pow_le_pow_left hlt.le _)
  apply ih (onClass x) (class_transitive x) hlt f hs
  apply (class_kernel x).trans
  rw [hN,h.abelian_centralizer hf hm.nontrivial]
  exact hk

end GI.Vector.Source
