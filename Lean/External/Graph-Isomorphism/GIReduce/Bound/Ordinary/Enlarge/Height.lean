module

public import GIReduce.Bound.Ordinary.Enlarge.Mass
public import GITheory.Group.Height.Bounds

@[expose] public section

/-!
# Height and mass after killing the perfect layer

A restoration coordinate is controlled by a minimal source. If that
source has a normal perfect core, one can charge the quotient by this
core instead. Both invariants decrease under this surjection without
any need for monotonicity under arbitrary subgroups.
-/

namespace GI.Faithful.Linked

open GI.Height

variable {R T : Type} [Group R] [Group T]

theorem kill_layer (f : R →* T) (hf : Function.Surjective f)
    (D : Subgroup R) [D.Normal] (hk : D ≤ f.ker) :
    ∃ q : (R ⧸ D) →* T, Function.Surjective q := by
  obtain ⟨q,hq⟩ := Simple.descend (QuotientGroup.mk' D) (QuotientGroup.mk'_surjective _) f
    ((QuotientGroup.ker_mk' _).le.trans hk)
  refine ⟨q,fun t => ?_⟩
  obtain ⟨g,rfl⟩ := hf t
  exact ⟨_,hq g⟩

theorem image_measure [Finite R] [Finite T] (f : R →* T) (hf : Function.Surjective f) :
    height T ≤ height R ∧ mass T ≤ mass R :=
  ⟨height.le_iff.mpr ((height.at_height R).image f hf),mass.image f hf⟩

namespace Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)
    [Finite G] (z : GeneratorCoset x.grouped.P.hull)

theorem frame_bound (a : Fin (x.grouped.frame z).m)
    (ha : Nontrivial ((x.grouped.frame z).Part a)) :
    ∃ j, x.Minimal j ∧ Nontrivial (x.Source j) ∧
      height ((x.grouped.frame z).Part a) ≤ height (x.Source j) ∧
      mass ((x.grouped.frame z).Part a) ≤ mass (x.Source j) ∧
      ∀ (D : Subgroup (x.Source j)) [D.Normal], x.Core j D →
        (Nontrivial (x.Source j ⧸ D) ∧
          height ((x.grouped.frame z).Part a) ≤ height (x.Source j ⧸ D) ∧
          mass ((x.grouped.frame z).Part a) ≤ mass (x.Source j ⧸ D)) := by
  obtain ⟨j,hj,f,hf,hk⟩ := x.frame_minimal z a ha
  obtain ⟨hht,hm⟩ := image_measure f hf
  refine ⟨j,hj,hf.nontrivial,hht,hm,?_⟩
  intro D _ hc
  obtain ⟨q,hq⟩ := kill_layer f hf D (hk D hc)
  exact ⟨hq.nontrivial,image_measure q hq⟩

end Presented
end GI.Faithful.Linked
