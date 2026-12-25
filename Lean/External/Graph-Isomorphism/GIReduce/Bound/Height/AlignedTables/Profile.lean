module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.AlignedTables.Embedding

@[expose] public section

/-!
# Recovering the comparison data at a fixed point of independent enlargement
-/

namespace GI.Faithful.Linked.Presented.Common.Inside

open Function GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {C : x.Common} {A : x.Side}
    (h : C.Inside A) {Φ : ℝ} (R : Schedule A.projection Φ)

def shifted (z : A.projection.hull) : Set C.group := {g | h.inclusion g * z ∈ R.expanded}

def Covers : Prop :=
  ∀ (i : Fin k) (g : C.projection.top.ker),
    ∃ u : C.projection.top.ker, h.inclusion u.val ∈ R.expanded ∧
      C.projection.original.coordinate i u = C.projection.original.coordinate i g

theorem member (y : C.projection.top.ker) :
    h.inclusion y.val ∈ R.expanded ↔
      (fun i => C.projection.original.coordinate i y) ∈ R.links.restricted h.embed := by
  have he : (fun i => h.embed i (C.projection.original.coordinate i y)) =
      Copies.rows A.projection (h.homogeneous y) := funext fun i => h.embed_apply i y
  change _ ↔ (fun i => h.embed i (C.projection.original.coordinate i y)) ∈ R.links.expanded
  rw [he]
  exact R.expanded_iff (h.homogeneous y)

theorem shifted_member {z : A.projection.hull} {b : C.group} (hb : b ∈ h.shifted R z)
    (y : C.projection.top.ker) :
    y.val*b ∈ h.shifted R z ↔
      (fun i => C.projection.original.coordinate i y) ∈ R.links.restricted h.embed := by
  rw [← h.member]
  change h.inclusion (y.val*b)*z ∈ R.expanded ↔ _
  rw [map_mul,mul_assoc]
  constructor
  · intro ht
    simpa only [mul_inv_cancel_right] using R.expanded.mul_mem ht
      (R.expanded.inv_mem (show h.inclusion b*z ∈ R.expanded from hb))
  exact fun ht => R.expanded.mul_mem ht hb

theorem common_onto (hc : h.Covers R) (i : Fin k) :
    Surjective (R.links.common h.embed i) := by
  intro a
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (C.projection.original.null i) a
  obtain ⟨u,hu,he⟩ := hc i g
  exact ⟨⟨_,(h.member R u).mp hu⟩,he⟩

variable [Finite Q]

omit [Finite Q] in
theorem selected {i : Fin k} (hs : R.links.Selected i) :
    R.links.W i = residual (R.level i) (A.presented.Source i) :=
  (Links.choose_selected _ _ _ hs).2

theorem aligned (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hc : h.Covers R) (hh : ∀ i, height (A.presented.Source i) ≤ R.level i + 1) :
    R.links.Aligned h.embed R.level where
  injective := h.injective
  onto := h.common_onto R hc
  same := R.links.level_eq R.level R.cost (fun _ hs => selected R hs) hh
  supported i hs y hy := by
    rw [selected R hs]
    exact residual_injective_le main estimates (h.embed i) (R.level i) hy

theorem profile (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hc : h.Covers R) (hh : ∀ i, height (A.presented.Source i) ≤ R.level i + 1)
    (T : C.presented.Cuts) (hl : T.level = R.level)
    (ha : ∀ i, R.links.Selected i → T.select i = true)
    (hz : ∀ i, R.links.Selected i → Subgroup.center (residual (T.level i) (C.presented.Source i)) = ⊥)
    (z : A.projection.hull) :
    T.Profile R.links h.embed (h.shifted R z) where
  aligned := hl.symm ▸ h.aligned R main estimates hc hh
  active := ha
  centered := hz
  test _ hb := h.shifted_member R hb

end GI.Faithful.Linked.Presented.Common.Inside
