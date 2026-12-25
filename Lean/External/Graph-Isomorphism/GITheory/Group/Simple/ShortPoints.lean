module

public import GITheory.Group.Simple.Markers

@[expose] public section

/-!
# A logarithmic point test for a nonabelian simple quotient

For a subgroup of a symmetric group mapping onto a nonabelian simple
group, a nonempty set of at most one plus the binary logarithm of the
degree has pointwise stabilizer with proper image. The dependence on
the solvability of finite simple outer automorphism groups is explicit.
-/

namespace GI

universe u v w

namespace Simple

variable {G S T ι X : Type*} [Group G] [Group S] [Group T]
  [IsSimpleGroup T] [Group.IsPerfect T]

theorem exists_square_ne_one : ∃ t : T, t * t ≠ 1 := by
  by_contra! h
  have hi (t : T) : t⁻¹ = t := inv_eq_of_mul_eq_one_right (h t)
  have hab : IsMulCommutative T := by
    apply isMulCommutative_iff.mpr
    intro a b
    rw [← hi (a * b), mul_inv_rev, hi, hi]
  exact top_ne_bot (Group.IsPerfect.commutator_eq_top.symm.trans
    ((commutator_eq_bot_iff T).mpr hab))

theorem power_test [IsSimpleGroup S] [Group.IsPerfect S] [Finite S] [Finite ι]
    [Group.IsSolvable (Outer S)] {M : Subgroup G} [M.Normal]
    (e : M ≃* (ι → S)) (ρ : RightAction G X) (hf : Function.Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) (x : X)
    (p : G →* T) (hp : Function.Surjective p) (hm : M ≤ p.ker)
    (hc : Subgroup.centralizer (M : Set G) ≤ p.ker) : ρ.ShortTest p := by
  let _ := Fintype.ofFinite ι
  let σ := powerAction ρ e
  have hs := power_transitive e ht
  have hfaith := power_faithful e hf
  have hn := Nat.le_log_of_pow_le (by decide : 1 < 2) (transitive_product σ hs hfaith x).1
  choose y hy using exists_marker σ x hs hfaith
  obtain ⟨t, ht'⟩ := exists_square_ne_one (T := T)
  let l := (Finset.univ : Finset ι).toList
  have hl : (x :: l.map y).length ≤ 1 + Nat.log 2 (Nat.card X) := by
    rw [Nat.card_eq_fintype_card] at hn
    simpa [l, Nat.add_comm] using Nat.add_le_add_left hn 1
  apply RightAction.ShortTest.of_list _ (by simp) hl t
  intro g hg he
  have hw : ∀ z ∈ x :: l.map y, ρ.actEquiv g⁻¹ z = z :=
    fun z hz => (ρ.act_eq_iff z z g).mp (hg z hz)
  have h2 : g * g ∈ (indexPerm e).ker := by
    rw [MonoidHom.mem_ker, map_mul]
    exact fixed_markers σ x _ _ (conjugation_intertwines ρ e g) (hw _ List.mem_cons_self) y hy
      (fun i => hw _ (List.mem_cons_of_mem _
        (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ i)))))
  have hq := MonoidHom.mem_ker.mp (index_kernel e p hp hm hc h2)
  rw [map_mul, he] at hq
  exact ht' hq

end Simple

theorem RightAction.short_points (outer : Simple.OuterSolvable.{u})
    {X : Type u} [Finite X] {G : Type v} [Group G]
    {T : Type w} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (ρ : RightAction G X) (p : G →* T) (hp : Function.Surjective p)
    (hk : ρ.toPerm.ker ≤ p.ker) : ρ.ShortTest p := by
  apply ShortTest.reduce_to_primitive _ ρ p hp hk
  intro H Y _ _ _ σ hs hf q hq
  apply ShortTest.primitive_cases σ hs hf q hq
  intro M hM hm hna ht hkill hc
  obtain ⟨S, _, _, _, _, ι, _, _, ⟨e⟩⟩ := hm.power hna
  have := outer S
  have := hs.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  exact Simple.power_test e σ hf ht x q hq hkill hc

/-- The permutation version states pointwise fixation in the usual
forward convention and exhibits a missing element of the quotient. -/
theorem short_points (outer : Simple.OuterSolvable.{u})
    {X : Type u} [Finite X] (Y : Subgroup (Equiv.Perm X))
    {T : Type v} [Group T] [IsSimpleGroup T] (hna : ¬ IsMulCommutative T)
    (f : Y →* T) (hf : Function.Surjective f) :
    ∃ s : Finset X, s.Nonempty ∧ s.card ≤ 1 + Nat.log 2 (Nat.card X) ∧
      ∃ t, ∀ g : Y, (∀ x ∈ s, g.val x = x) → f g ≠ t := by
  have := Simple.perfect_of_nonabelian hna
  let ρ := RightAction.ofPerm Y.subtype
  have hk : ρ.toPerm.ker ≤ f.ker := by
    rw [show ρ.toPerm = Y.subtype from RightAction.toPerm_ofPerm _,
      MonoidHom.ker_eq_bot _ Y.subtype_injective]
    exact bot_le
  obtain ⟨s, hs, hl, t, ht⟩ := ρ.short_points outer f hf hk
  refine ⟨s, hs, hl, t, ?_⟩
  intro g hg
  apply ht g
  intro x hx
  change (g.val)⁻¹ x = x
  exact g.val.symm_apply_eq.mpr (hg x hx).symm

end GI
