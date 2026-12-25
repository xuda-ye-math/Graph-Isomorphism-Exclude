module

public import GITheory.LogSquared.Positions.MixedSupport

@[expose] public section

/-!
# The light-only kernel is covered by the whole-position residual bound
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open Named Movement Module GI.Position GI.Position.WreathAction
variable {G I D X U : Type} [Group G] [Group U] [Fintype I] [Fintype D] [Fintype X]
    (A : Named G I) (L : Named G D) (f : G →* Wreath U X) {s r : ℕ}

variable [Finite G] (hr : 1 < r) (hs : 0 < s) (h : Control L f s) (hg : Gap A f r s)
include hr hs h hg

theorem residual (w : CompositionChain A.kernel) :
    w.beta ≤ 2^(245*Fintype.card X) := by
  let F := A.kernel
  let g := f.comp F.subtype
  let N := (slots g).kernel (s^2)
  have hn : N = ⊥ := by
    apply bot_unique
    change Subgroup.closure ((slots g).small (s^2)) ≤ ⊥
    rw [Subgroup.closure_le]
    rintro x ⟨H,hH,hc,hx⟩
    have he : H.map F.subtype = ⊥ := by
      by_contra hu
      have hz := A.in_kernel (Subgroup.map_subtype_le H)
      rcases hg _ (Group.IsPerfect.map F.subtype) hu with ha|hb
      · omega
      have hd : support f (H.map F.subtype) ≤ s^2 := by
        rw [← support_map]
        exact hc
      have ht : s^2 ≤ limit r s := (Nat.le_mul_of_pos_left _ (show 0 < r by omega)).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
      exact hb.not_ge (hd.trans ht)
    exact (Subgroup.map_injective F.subtype_injective
      (he.trans (Subgroup.map_bot _).symm)).le hx
  let p := QuotientGroup.mk' N
  have : Group.IsSolvable p.ker := by
    unfold p
    rw [QuotientGroup.ker_mk',hn]
    infer_instance
  obtain ⟨v⟩ := CompositionChain.exists_for (F ⧸ N)
  rw [Supplement.beta p (QuotientGroup.mk'_surjective N) w v]
  exact WreathAction.residual_bound g (pow_pos hs _) h.1
    (Control.subgroup L f h F).2.1 v

def bill (A : Named G I) (L : Named G D) (X : Type) [Fintype X] :=
  Upper.fixedRate * (A.dimensions + L.dimensions) + 245*Fintype.card X

theorem beta [∀ i, Finite (A.E i)] [∀ i, Finite (L.E i)] (main : CFSG)
    (hw : ∀ i, A.width i ≤ r) (u : CompositionChain G) : u.beta ≤ 2^(bill A L X) := by
  obtain ⟨w⟩ := CompositionChain.exists_for A.kernel
  obtain ⟨v⟩ := CompositionChain.exists_for (G ⧸ A.kernel)
  rw [Named.decompose A.kernel u v w,bill,pow_add]
  exact Nat.mul_le_mul (A.split_image L main hr hs hw h.2.2.2.1 h.2.2.1
    (split A L f h hg) v) (residual A L f hr hs h hg w)

end Mixed

end GI.LogSquared.Positions
end

