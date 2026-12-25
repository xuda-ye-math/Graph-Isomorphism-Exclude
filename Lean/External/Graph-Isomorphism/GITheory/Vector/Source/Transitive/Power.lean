module

public import GITheory.Vector.Source.Transitive.Coordinates

@[expose] public section

/-!
# The case of a killed nonabelian minimal normal subgroup

Separate the factors seen on the permutation of positions from those
seen on its kernel. All the latter form a single simultaneous quotient
of a subgroup of one outer group. The two bounds multiply within the
square of the original degree raised to the chosen exponent.
-/

namespace GI.Vector.Source

open RightAction Simple Function

variable {G X I S : Type} [Group G] [Group S] [IsSimpleGroup S] [Group.IsPerfect S]
    [Finite S] [Finite I] [Nonempty I] {M : Subgroup G} [M.Normal]
    {ρ : RightAction G X} {c : ℕ}

theorem power [Finite G] (outer : OuterSections c) (h : ρ.Primitive)
    (hf : Injective ρ.toPerm) (hm : MinimalNormal M) (e : M ≃* (I → S))
    (ih : Smaller (Nat.card X) c)
    {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (f : G →* ∀ i, T i) (hs : Surjective f) (hM : M ≤ f.ker)
    (hZ : Subgroup.centralizer (M : Set G) ≤ f.ker) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*c) := by
  classical
  obtain ⟨x⟩ := h.nontrivial.to_nonempty
  have ht := h.normal_transitive hf M hm.nontrivial
  obtain ⟨hsmall,hsize⟩ := transitive_product (powerAction ρ e)
    (power_transitive e ht) (power_faithful e hf) x
  have hlt := Nat.lt_two_pow_self.trans_le hsmall
  let τ := ofPerm (indexPerm e)
  have hτ : τ.Transitive := by
    intro i j
    obtain ⟨g,hg⟩ := positions_transitive e hm i j
    exact ⟨g⁻¹,by simpa [τ] using hg⟩
  let K := (indexPerm e).ker
  let P := fun i => K ≤ (coord f i).ker
  have h₁ := ih τ hτ hlt (project f P) (project_surjective hs P) (by
    rw [show τ.toPerm = indexPerm e from toPerm_ofPerm _]
    exact le_ker (fun i => i.property))
  let Q := fun i => ¬ P i
  let j := Classical.arbitrary I
  have hQ (i : Subtype Q) : K.map (coord f i.val) = ⊤ :=
    map_ker_eq_top _ (coord_surjective hs i.val) _ i.property
  have hN := normal_surjective (project_surjective hs Q) K hQ
  have hk : (onOuter e j).ker ≤ ((project f Q).comp K.subtype).ker := by
    apply le_ker
    intro i
    exact through_outer e hm j (coord f i.val) (coord_surjective hs i.val)
      (fun _ hu => congrFun (MonoidHom.mem_ker.mp (hM hu)) _)
      (fun _ hu => congrFun (MonoidHom.mem_ker.mp (hZ hu)) _) i.property
  obtain ⟨q,hq,_⟩ := descend_range _ _ hN hk
  have h₂ := outer S ⟨_,q,hq⟩
  rw [← Fintype.prod_subtype_mul_prod_subtype P]
  apply (Nat.mul_le_mul h₁ h₂).trans
  rw [pow_mul,← mul_pow,pow_mul]
  exact Nat.pow_le_pow_left ((position_cost S _ Nat.card_pos).trans hsize) _

end GI.Vector.Source
