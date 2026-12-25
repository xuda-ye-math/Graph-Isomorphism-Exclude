module

public import GITheory.Abelian.Types.Available
public import GITheory.Abelian.Types.Joint

@[expose] public section

/-!
# The independently enlarged linear group

Elements remember their top and one linear bijection. Each restriction to
a source component must come from an original lift of that same top.
This realizes the enlargement without a permutation domain on all vectors.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

abbrev Ambient (F Q V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  Q × (V ≃ₗ[F] V)

def operate : LinearRight F (Ambient F Q V) V where
  act z := z.2.symm.toLinearMap
  act_one _ := rfl
  act_mul _ _ _ := rfl

def Allows (z : Ambient F Q V) : Prop :=
  ∀ a : Index ρ H, ∃ g, p.π g = z.1 ∧ ∀ v ∈ part a, ρ.act g v = operate.act z v

def enlarged : Subgroup (Ambient F Q V) where
  carrier := {z | p.Allows ρ z}
  one_mem' := fun _ => ⟨1,map_one _,fun v _ => ρ.act_one v⟩
  mul_mem' := by
    intro z w hz hw a
    obtain ⟨g,hg,hz⟩ := hz a
    obtain ⟨k,hk,hw⟩ := hw ((action ρ H).act a g)
    refine ⟨g*k,by rw [map_mul,hg,hk]; rfl,?_⟩
    intro v hv
    rw [ρ.act_mul,hw _ (moved a g hv),hz v hv,operate.act_mul]
  inv_mem' := by
    intro z hz a
    let b := (p.labels ρ).act a z.1⁻¹
    obtain ⟨g,hg,hz⟩ := hz b
    refine ⟨g⁻¹,by rw [map_inv,hg]; rfl,?_⟩
    intro v hv
    have he : (action ρ H).act a g⁻¹ = b := by rw [← p.labels_apply,map_inv,hg]
    have hm := moved a g⁻¹ hv
    rw [he] at hm
    apply operate.vectors.actEquiv z |>.injective
    change operate.act z _ = operate.act z _
    rw [← hz _ hm]
    exact (ρ.vectors.inv_act v g).trans (operate.vectors.inv_act v z).symm

def original : G →* p.enlarged ρ :=
  (p.π.prod ρ.left).codRestrict (p.enlarged ρ) fun g _ => ⟨g,rfl,fun _ _ => rfl⟩

def top : p.enlarged ρ →* Q := (MonoidHom.fst _ _).comp (p.enlarged ρ).subtype

def linear : LinearRight F (p.enlarged ρ) V where
  act z := operate.act z.val
  act_one _ := rfl
  act_mul _ _ _ := rfl

theorem original_top (g : G) : p.top ρ (p.original ρ g) = p.π g := rfl

theorem original_act (g : G) (v : V) : (p.linear ρ).act (p.original ρ g) v = ρ.act g v := rfl

theorem top_onto : Function.Surjective (p.top ρ) :=
  fun q => ⟨p.original ρ (p.lift q),p.right_inv q⟩

theorem witness (z : p.enlarged ρ) (a : Index ρ H) :
    ∃ g, p.π g = p.top ρ z ∧ ∀ v ∈ part a, ρ.act g v = (p.linear ρ).act z v :=
  z.property a

theorem moved_to (z : p.enlarged ρ) (a : Index ρ H) {v : V} (hv : v ∈ part a) :
    (p.linear ρ).act z v ∈ part ((p.labels ρ).act a (p.top ρ z)) := by
  obtain ⟨g,hg,he⟩ := p.witness ρ z a
  rw [← he v hv,← hg,p.labels_apply]
  exact moved a g hv

theorem ext {z w : p.enlarged ρ} (ht : p.top ρ z = p.top ρ w)
    (he : ∀ v, (p.linear ρ).act z v = (p.linear ρ).act w v) : z = w := by
  apply Subtype.ext
  refine Prod.ext ht ?_
  exact LinearEquiv.symm_bijective.injective (LinearEquiv.ext he)

end GI.Abelian.Types.Projection
