module

public import GITheory.Group.Height.Alignment.Block

@[expose] public section

/-!
# Kernel comparisons and the unselected potential bound

The selection rule uses the main and residual projections together.
If another main kernel is strictly smaller, its corresponding residual
kernel is below the original kernel as well. Thus every unselected main
image is a quotient of one of the residual images.
-/

namespace GI.Height.Alignment

open Function Subgroup

structure Links (K : Type) [Group K] {I : Type} (A : I → Type) [∀ i, Group (A i)] where
  row : ∀ i, K →* A i
  onto : ∀ i, Surjective (row i)
  block : ∀ i, Block (A i)

namespace Links

variable {K I : Type} [Group K] {A : I → Type} [∀ i, Group (A i)] (L : Links K A)

abbrev W (i : I) := (L.block i).W

abbrev main (i : I) : K →* Main (L.W i) := (mainMap (L.W i)).comp (L.row i)

abbrev remainder (i : I) : K →* A i ⧸ L.W i := (QuotientGroup.mk' (L.W i)).comp (L.row i)

theorem main_onto (i : I) : Surjective (L.main i) := (QuotientGroup.mk'_surjective _).comp (L.onto i)

theorem remainder_onto (i : I) : Surjective (L.remainder i) :=
  (QuotientGroup.mk'_surjective _).comp (L.onto i)

theorem remainder_iff (i : I) (x : K) : L.remainder i x = 1 ↔ L.row i x ∈ L.W i :=
  QuotientGroup.eq_one_iff _

theorem joint (i : I) (x : K) (hm : L.main i x = 1) (hr : L.remainder i x = 1) :
    L.row i x = 1 := Alignment.joint (L.block i).centerless _ hm hr

theorem separate (h : ∀ x : K, (∀ i, L.row i x = 1) → x = 1) (x : K)
    (hm : ∀ i, L.main i x = 1) (hr : ∀ i, L.remainder i x = 1) : x = 1 :=
  h x fun i => L.joint i x (hm i) (hr i)

def Selected (i : I) : Prop :=
  (∀ j, ¬ (L.remainder j).ker ≤ (L.main i).ker) ∧
    (∀ j, (L.main j).ker ≤ (L.main i).ker → (L.main j).ker = (L.main i).ker)

variable {L} {i j : I}

theorem Selected.marked (h : L.Selected i) : L.W i ≠ ⊥ := by
  intro he
  apply h.1 i
  intro x hx
  have hx' : L.row i x = 1 := mem_bot.mp (he.le ((L.remainder_iff i x).mp hx))
  rw [MonoidHom.mem_ker,main,MonoidHom.comp_apply,hx',map_one]

theorem Selected.transfer (h : L.Selected i) (he : (L.main i).ker = (L.main j).ker) :
    L.Selected j := by
  unfold Selected
  rw [← he]
  exact h

theorem below (h : (L.main j).ker < (L.main i).ker) :
    (L.remainder j).ker ≤ (L.main i).ker := by
  let V := (L.main i).ker.map (L.main j)
  have hn : V.Normal := (L.main i).normal_ker.map _ (L.main_onto j)
  have he : V ≠ ⊥ := fun hv => h.not_ge ((Subgroup.map_eq_bot_iff _).mp hv)
  have hl := (L.block j).major V hn he
  intro x hx
  have hy : L.main j x ∈ V :=
    hl (mem_map_of_mem (mainMap _) ((L.remainder_iff j x).mp hx))
  obtain ⟨y,hy,he⟩ := hy
  have hv : y⁻¹*x ∈ (L.main j).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  simpa using (L.main i).ker.mul_mem hy (h.le hv)

theorem unselected_below (h : ¬ L.Selected i) :
    ∃ j, (L.remainder j).ker ≤ (L.main i).ker := by
  by_contra! hn
  exact h ⟨hn,fun j hj => by_contra fun he => hn j (below (lt_of_le_of_ne hj he))⟩

theorem unselected_image (h : ¬ L.Selected i) :
    ∃ j, ∃ f : (A j ⧸ L.W j) →* Main (L.W i),
      Surjective f ∧ ∀ x, f (L.remainder j x) = L.main i x := by
  obtain ⟨j,hj⟩ := unselected_below h
  obtain ⟨f,hf⟩ := Simple.descend _ (L.remainder_onto j) _ hj
  refine ⟨j,f,?_,hf⟩
  intro y
  obtain ⟨x,rfl⟩ := L.main_onto i y
  exact ⟨_,hf x⟩

variable [∀ i, Finite (A i)] {Φ : ℝ}

theorem unselected_main (hc : ∀ j, (L.block j).Cost Φ)
    (h : ¬ L.Selected i) (hn : Nontrivial (Main (L.W i))) :
    potential (Main (L.W i)) + 1/32 ≤ Φ := by
  obtain ⟨j,f,hf,_⟩ := unselected_image h
  have hp := potential.mono hn (height.le_iff.mpr ((height.at_height _).image f hf))
    (mass.image f hf)
  exact (add_le_add_left hp _).trans ((hc j).remainder hf.nontrivial)

theorem unselected (hc : ∀ j, (L.block j).Cost Φ)
    (h : ¬ L.Selected i) (hn : Nontrivial (A i)) : potential (A i) + 1/64 ≤ Φ :=
  (hc i).transfer hn (unselected_main hc h)

end Links
end GI.Height.Alignment
