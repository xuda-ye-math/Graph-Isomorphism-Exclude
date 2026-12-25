module

public import GITheory.Vector.Source.Transitive.Products

@[expose] public section

/-!
# The two transitive actions of a block system

Each simple projection which survives on the block kernel is detected
on some block. Conjugating that block to a prescribed one makes the
choice simultaneous. The whole setwise stabilizer acts transitively on
that block, so no minimality of the partition is needed.
-/

namespace GI.Vector.Source

open RightAction Simple Function

variable {G X : Type} [Group G] {ρ : RightAction G X} {r : Setoid X}

private theorem block_transitive (ht : ρ.Transitive) (hr : ρ.Invariant r)
    (i : Quotient r) : (hr.onBlock i).Transitive := by
  intro x y
  obtain ⟨g,hg⟩ := ht x.val y.val
  have h : g ∈ hr.setwise i := by
    rw [Invariant.setwise,mem_stabilizer,← x.property,onBlocks_mk,hg,y.property,x.property]
  exact ⟨⟨g,h⟩,Subtype.ext hg⟩

private theorem block_kernel_le [Finite X] (ht : ρ.Transitive) (hr : ρ.Invariant r)
    (i : Quotient r) {S : Type} [Group S] [IsSimpleGroup S] [Group.IsPerfect S]
    (p : G →* S) (hk : ρ.toPerm.ker ≤ p.ker) (hs : hr.kernel.map p = ⊤) :
    (hr.onBlock i).toPerm.ker ≤ (p.comp (hr.setwise i).subtype).ker := by
  obtain ⟨j,_,hj⟩ := hr.block_quotient p hk hs
  obtain ⟨g,hg⟩ := ht.onBlocks hr j i
  intro a ha
  have hfix (x : Block j) : ρ.act x.val (g * a.val * g⁻¹) = x.val := by
    let y : Block i := ⟨ρ.act x.val g,by rw [← onBlocks_mk hr,x.property,hg]⟩
    have he : ρ.act (ρ.act x.val g) a.val = ρ.act x.val g :=
      congrArg Subtype.val (((hr.onBlock i).ker_iff_fixed a).mp ha y)
    rw [ρ.act_mul,ρ.act_mul,he,ρ.act_inv]
  let x : Block j := ⟨j.out,j.out_eq⟩
  let b : hr.setwise j := ⟨_,hr.setwise_of_fix j _ x (hfix x)⟩
  have hb : b ∈ (hr.onBlock j).toPerm.ker :=
    ((hr.onBlock j).ker_iff_fixed b).mpr (fun y => Subtype.ext (hfix y))
  have he : g * a.val * g⁻¹ ∈ p.ker := hj hb
  have hh := p.normal_ker.conj_mem' _ he g
  simpa [mul_assoc] using hh

theorem imprimitive [Finite G] [Finite X] [Nonempty X] {c : ℕ} (ht : ρ.Transitive)
    (hr : ρ.Invariant r) (hb : r ≠ ⊥) (hu : r ≠ ⊤)
    (ih : Smaller (Nat.card X) c) : Bound ρ c := by
  classical
  intro ι _ T _ _ _ _ f hf hk
  let P := fun i => hr.kernel ≤ (coord f i).ker
  let j := Quotient.mk r (Classical.arbitrary X)
  have : Nonempty (Quotient r) := ⟨j⟩
  have : Nonempty (Block j) := ⟨j.out,j.out_eq⟩
  have h₁ := ih (ρ.onBlocks r hr) (ht.onBlocks hr) (blocks_smaller hb)
    (project f P) (project_surjective hf P) (le_ker (fun i => i.property))
  let Q := fun i => ¬ P i
  have hQ (i : Subtype Q) : hr.kernel.map (coord f i.val) = ⊤ :=
    map_ker_eq_top _ (coord_surjective hf i.val) _ i.property
  have hs : Surjective ((project f Q).comp (hr.setwise j).subtype) := by
    intro t
    obtain ⟨x,hx⟩ := normal_surjective (project_surjective hf Q) hr.kernel hQ t
    exact ⟨Subgroup.inclusion (hr.kernel_le j) x,hx⟩
  have h₂ := ih (hr.onBlock j) (block_transitive ht hr j) (block_smaller hu j)
    _ hs (le_ker (fun i => block_kernel_le ht hr j (coord f i.val)
      (fun _ hx => congrFun (MonoidHom.mem_ker.mp (hk hx)) _) (hQ i)))
  rw [← Fintype.prod_subtype_mul_prod_subtype P,← ht.block_product hr j,mul_pow]
  exact Nat.mul_le_mul h₁ h₂

end GI.Vector.Source
