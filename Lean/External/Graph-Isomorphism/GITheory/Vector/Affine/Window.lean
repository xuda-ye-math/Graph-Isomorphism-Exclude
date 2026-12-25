module

public import GITheory.Vector.Affine.Restriction

@[expose] public section

/-!
# A component represented by the quotient by a fixed space

The other summands are contained in the kernel, and together
with the selected summand span the whole module. On the subgroup
stabilizing its label the quotient is a simple module.
-/

namespace GI.Vector.Affine.System

open GI.FiniteAlgebra Subgroup

variable {F G V I : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {f : G → V} {M : Subgroup G} (S : System ρ f M I)

abbrev window (i : I) := fixed ρ (S.A i)

abbrev localGroup (i : I) := S.labels.stabilizer i

theorem mem_local {i : I} {g : G} : g ∈ S.localGroup i ↔ S.labels.act i g = i := Iff.rfl

theorem moves_window (i : I) (g : G) {v : V} (hv : v ∈ S.window i) :
    ρ.act g v ∈ S.window (S.labels.act i g) := by
  intro a ha
  have h := (S.moves _ g⁻¹ a).mp ha
  rw [inv_inv,S.labels.act_inv] at h
  rw [← ρ.act_mul,show g*a = g*a*g⁻¹*g from (inv_mul_cancel_right _ _).symm,
    ρ.act_mul,hv _ h]

theorem stable (i : I) : StableOn ρ (S.localGroup i) (S.window i) := by
  intro g hg v hv
  have h := S.moves_window i g hv
  rwa [S.mem_local.mp hg] at h

theorem separate {i j : I} (h : j ≠ i) : S.piece j ≤ S.window i :=
  fun _ hv => S.mem_piece.mp hv _ (Ne.symm h)

theorem all_zero (h : NoFixed ρ M) {v : V} (hv : ∀ i, v ∈ S.window i) : v = 0 := by
  have he : M ≤ ρ.vectors.stabilizer v :=
    S.together.ge.trans (iSup_le fun i a ha => hv i a ha)
  exact h v fun _ hg => he hg

variable [Finite V] [Finite I] [Finite G] [M.Normal] (hs : ρ.Simple)
    (hc : ρ.Cocycle f) (hm : NoFixed ρ M) (hn : ¬ Principal ρ f)

include hs hc hm hn

theorem in_local (i : I) : M ≤ S.localGroup i := by
  intro g hg
  apply S.mem_local.mpr
  by_contra h
  apply S.nonzero hs hc hm hn i
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have he := S.separate h (S.moved i g v hv)
  have ht : ρ.act g v ∈ S.piece i := fixed_stable (S.rest_normal i) g hg v hv
  exact (ρ.bijective g).1 ((S.joint hm ht he).trans (map_zero _).symm)

theorem window_sup (i : I) : S.piece i ⊔ S.window i = ⊤ := by
  refine top_unique ((S.spans hs hc hm hn).ge.trans (iSup_le fun j => ?_))
  by_cases h : j = i
  · rw [h]; exact le_sup_left
  · exact (S.separate h).trans le_sup_right

theorem window_maximal (i : I) (U : Submodule F V)
    (hu : StableOn ρ (S.localGroup i) U) (hle : S.window i ≤ U) :
    U = S.window i ∨ U = ⊤ := by
  apply or_iff_not_imp_left.mpr
  intro h
  have he : ¬ U ≤ S.window i := fun he => h (le_antisymm he hle)
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp he
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp
    ((S.window_sup hs hc hm hn i).ge (show v ∈ (⊤ : Submodule F V) from Submodule.mem_top))
  have hz' : z ∈ U := (U.add_mem_iff_left (hle hw)).mp hv
  have hnz : z ≠ 0 := fun e => hv' (e.symm ▸ (S.window i).add_mem (Submodule.zero_mem _) hw)
  let T := ⨆ g, (U ⊓ S.piece i).map (ρ.act g)
  have hT : T ≤ U := by
    apply iSup_le
    rintro g _ ⟨x,hx,rfl⟩
    by_cases eg : S.labels.act i g = i
    · exact hu g eg x hx.1
    · exact hle (S.separate eg (S.moved i g x hx.2))
  have ht : z ∈ T :=
    (le_iSup (fun g => (U ⊓ S.piece i).map (ρ.act g)) 1)
      ⟨z,⟨hz',hz⟩,ρ.act_one z⟩
  have ht' (g : G) : T.map (ρ.act g) ≤ T := by
    unfold T
    rw [Submodule.map_iSup]
    apply iSup_le
    intro a
    refine le_trans ?_ (le_iSup _ (a*g))
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,ρ.act_mul a g x⟩
  exact top_unique (((hs T ht').resolve_left
    (fun e => hnz ((Submodule.eq_bot_iff _).mp e z ht))).ge.trans hT)

end GI.Vector.Affine.System
