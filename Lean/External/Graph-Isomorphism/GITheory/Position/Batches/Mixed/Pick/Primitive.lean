module

public import GITheory.Position.Batches.Mixed.Pick.Patches
public import GITheory.Group.Abelian.PrimitiveOrder

@[expose] public section

/-!
# Bounded-index choice in a primitive region

The only simple-group estimate needed here is the elementary bound on
the number of automorphisms from the images of a short generating list.
The subgroup constructed in the nonabelian case acts trivially on just
one factor. No assumption on outer automorphism groups is used.
-/

noncomputable section
namespace GI.Position.Batches.Mixed.Pick

open GI.Simple

variable {G X : Type} [Group G] [Fintype X] {t n : ℕ}
  {ρ : RightAction G X}

def Chosen (ρ : RightAction G X) (t n : ℕ) : Prop :=
  ∃ (K : Subgroup G) (B : Finset X), K.index ≤ 2^(3*t^2) ∧
    n ≤ B.card ∧ B.card ≤ 2*n ∧ Holds ρ K B

theorem aut_le (G : Type) [Group G] [Finite G] (h : Nat.card G ≤ 2^t) :
    Nat.card (MulAut G) ≤ 2^(t^2) := by
  rw [sq,pow_mul]
  have hl := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by decide)] at hl
  exact (automorphism_count _).trans ((Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (by positivity) hl))

theorem factor_perm {r : ℕ} (h : 2^r ≤ 2^t) : r.factorial ≤ 2^(t^2) := by
  have he := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  rw [sq,pow_mul]
  exact (Nat.factorial_le_pow r).trans ((Nat.pow_le_pow_left
    ((Nat.lt_two_pow_self (n := r)).le.trans h) _).trans (Nat.pow_le_pow_right (by positivity) he))

theorem by_order [Finite G] (hd : n ≤ Fintype.card X) (h : Nat.card G ≤ 2^(3*t^2)) :
    Chosen ρ t n := by
  obtain ⟨B,_,hc⟩ := Finset.exists_subset_card_eq
    (hd.trans_eq (Finset.card_univ (α := X)).symm)
  refine ⟨⊥,B,Subgroup.index_bot.trans_le h,hc.ge,by omega,?_⟩
  intro g hg x hx
  rwa [Subgroup.mem_bot.mp hg,ρ.act_one]

theorem by_power {T ι : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [Finite T] [Finite ι] [Nonempty ι] {M : Subgroup G} [M.Normal]
    (e : M ≃* (ι → T)) (x : X)
    (hg : SimpleBound t G) (hp : (powerAction ρ e).Transitive)
    (hf : Function.Injective (powerAction ρ e).toPerm)
    (ht : Nat.card X ≤ 2^t) (hn : 1 < n) (hd : n ≤ Fintype.card X) : Chosen ρ t n := by
  classical
  let := Fintype.ofFinite ι
  have hr := (transitive_product _ hp hf x).1
  obtain ⟨A,i,hi,ha,hb⟩ := crossing _ hp x hn hd
  have hT : Nat.card T ≤ 2^t := by
    apply hg T
    · refine ⟨M,(Pi.evalMonoidHom (fun _ => T) i).comp e.toMonoidHom,?_⟩
      intro y
      exact ⟨e.symm (fun _ => y),by simp⟩
    · exact fun h => top_ne_bot
        (Group.IsPerfect.commutator_eq_top.symm.trans ((commutator_eq_bot_iff _).mpr h))
  have hK : (locks ρ e x i).index ≤ 2^(3*t^2) := by
    have h' : t ≤ t^2 := Nat.le_self_pow (by decide) _
    refine (lock_index _ _ _ _).trans ((Nat.mul_le_mul (Nat.mul_le_mul ht (aut_le T hT))
      (factor_perm (hr.trans ht))).trans ?_)
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs (y) (hy : y ∈ patch (powerAction ρ e) x (insert i A)) :
      ∃ W : Finset X, y ∈ W ∧ W.card ≤ n ∧ Holds ρ (locks ρ e x i) W := by
    obtain ⟨u,hu,rfl⟩ := (in_patch _ _ _ _).mp hy
    refine ⟨_,?_,?_,patch_stable ρ e x i hi hu⟩
    · exact Finset.mem_map.mpr ⟨_,patch_self _ _ _,rfl⟩
    · rw [Finset.card_map]
      exact ha.le
  obtain ⟨B,h₁,h₂,h₃⟩ := greedy _ (by omega) hb hs
  exact ⟨_,B,hK,h₁,h₂,h₃⟩

theorem primitive_faithful [Finite G] (hp : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    (hg : SimpleBound t G) (ht : Nat.card X ≤ 2^t) (hn : 0 < n)
    (hd : n ≤ Fintype.card X) : Chosen ρ t n := by
  have := hp.nontrivial
  obtain ⟨x⟩ : Nonempty X := inferInstance
  by_cases h₁ : n = 1
  · subst n
    refine ⟨ρ.stabilizer x,{x},(Selection.index_stabilizer _ _).trans (ht.trans ?_),
      (Finset.card_singleton _).ge,by simp,?_⟩
    · exact Nat.pow_le_pow_right (by decide) (by have : t ≤ t^2 := Nat.le_self_pow (by decide) _; omega)
    · intro g hg y hy
      rw [Finset.mem_singleton.mp hy,ρ.mem_stabilizer _ _ |>.mp hg]
      exact Finset.mem_singleton_self _
  rcases subsingleton_or_nontrivial G with h|h
  · exact by_order hd (by rw [Nat.card_unique]; exact Nat.pow_pos (by decide))
  obtain ⟨M,_,_,hm⟩ := exists_minimalNormal (⊤ : Subgroup G) top_ne_bot
  by_cases ha : IsMulCommutative M
  · have hc := (hp.abelian_card hf hm.nontrivial).le.trans ht
    apply by_order hd
    refine (Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos)
      (hp.affine_dvd hf hm.nontrivial)).trans ((Nat.mul_le_mul (aut_le _ hc) hc).trans ?_)
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have : t ≤ t^2 := Nat.le_self_pow (by decide) _
    omega
  obtain ⟨T,_,_,_,_,ι,_,_,⟨e⟩⟩ := hm.power ha
  exact by_power e x hg (power_transitive _ (hp.normal_transitive hf M hm.nontrivial))
    (power_faithful _ hf) ht (by omega) hd

theorem primitive_choice (hp : ρ.Primitive) (hg : SimpleBound t ρ.toPerm.range)
    (ht : Nat.card X ≤ 2^t) (hn : 0 < n) (hd : n ≤ Fintype.card X) : Chosen ρ t n := by
  obtain ⟨K,B,hi,hc,hs,h⟩ := primitive_faithful hp.range
    (by rw [RightAction.toPerm_ofPerm]; exact Subgroup.subtype_injective _) hg ht hn hd
  refine ⟨K.comap ρ.toPerm.rangeRestrict,B,?_,hc,hs,?_⟩
  · rwa [Subgroup.index_comap_of_surjective _ ρ.toPerm.rangeRestrict_surjective]
  · intro g hx x hy
    have he := h _ (Subgroup.mem_comap.mp hx) _ hy
    change (ρ.toPerm g)⁻¹ x ∈ B at he
    rwa [RightAction.inv_toPerm_apply] at he

end GI.Position.Batches.Mixed.Pick
