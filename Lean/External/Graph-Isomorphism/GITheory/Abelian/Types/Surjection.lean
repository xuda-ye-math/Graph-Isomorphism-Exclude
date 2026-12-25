module

public import GITheory.Abelian.Types.Synchronized
public import GITheory.Abelian.Types.Patches

@[expose] public section

/-!
# Denotation of synchronized lifts

The synchronized group maps onto the independent enlargement. Its
denominator consists of the individual linear kernels over the identity.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

variable [Finite V] [Fintype (Index ρ H)]

def denote : p.synchronized ρ →* p.enlarged ρ where
  toFun z := p.stitch ρ (p.outer ρ z) (p.row ρ z) (p.row_top ρ z)
  map_one' := p.ext_components ρ (by rw [p.stitch_top,map_one,map_one]) fun a v hv =>
    p.stitch_act ρ _ _ _ a hv |>.trans (ρ.act_one v)
  map_mul' z w := p.ext_components ρ (map_mul (p.outer ρ) _ _) fun a v hv => by
      have hm := moved a (p.row ρ z a) hv
      rw [p.row_label] at hm
      rw [p.stitch_act ρ _ _ _ a hv,p.row_mul,ρ.act_mul,LinearRight.act_mul,
        p.stitch_act ρ _ _ _ a hv,p.stitch_act ρ _ _ _ _ hm]

theorem denote_top (z : p.synchronized ρ) : p.top ρ (p.denote ρ z) = p.outer ρ z := rfl

theorem denote_act (z : p.synchronized ρ) (a : Index ρ H) {v : V} (hv : v ∈ part a) :
    (p.linear ρ).act (p.denote ρ z) v = ρ.act (p.row ρ z a) v :=
  p.stitch_act ρ _ _ (p.row_top ρ z) a hv

theorem denote_onto : Function.Surjective (p.denote ρ) := by
  intro w
  choose f hf he using p.witness ρ w
  refine ⟨p.pack ρ (p.top ρ w) f hf,p.ext_components ρ rfl ?_⟩
  intro a v hv
  exact (p.denote_act ρ _ a hv).trans (he _ v hv)

theorem denote_together (g : G) : p.denote ρ (p.together ρ g) = p.original ρ g :=
  p.ext_components ρ rfl fun a _ hv => p.denote_act ρ _ a hv

theorem denote_separately (f : Index ρ H → H) :
    p.denote ρ (p.separately ρ f) = p.copies ρ f := rfl

theorem denote_kernel (z : p.synchronized ρ) :
    z ∈ (p.denote ρ).ker ↔ p.outer ρ z = 1 ∧
      ∀ a : Index ρ H, ∀ v ∈ part a, ρ.act (p.row ρ z a) v = v := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hz
    refine ⟨by rw [← p.denote_top,hz,map_one],fun a v hv => ?_⟩
    rw [← p.denote_act ρ z a hv,hz,LinearRight.act_one]
  · rintro ⟨hz,hf⟩
    refine p.ext_components ρ (by rw [p.denote_top,hz,map_one]) ?_
    intro a v hv
    rw [p.denote_act ρ z a hv,hf a v hv,LinearRight.act_one]

theorem denote_mem (x y : V) (z : p.synchronized ρ) :
    p.denote ρ z ∈ p.seek ρ x y ↔
      ∀ a, p.row ρ z a ∈ table ρ H x y a ((p.labels ρ).act a (p.outer ρ z)) :=
  p.stitch_iff ρ x y _ _ (p.row_top ρ z)

end GI.Abelian.Types.Projection
