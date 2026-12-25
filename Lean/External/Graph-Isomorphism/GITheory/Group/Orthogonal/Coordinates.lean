module

public import GITheory.Group.Orthogonal.Witt
public import GITheory.Group.Classical.Models

@[expose] public section

/-!
# Transport of orthogonal groups through linear coordinates

An isometry from any coordinate model gives the same central
quotient problem on the model. The acting group may be any subgroup
of the general linear group containing the derived isometry group.
-/

namespace GI.Orthogonal

open ClassicalGroup
variable {F U V T : Type*} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [Group T]

def group (Q : V → F) : Subgroup (V ≃ₗ[F] V) :=
  isometries fun x _ => Q x

theorem mem_group (Q : V → F) (g : V ≃ₗ[F] V) :
    g ∈ group Q ↔ ∀ x, Q (g x) = Q x :=
  ⟨fun h x => h x x,fun h x _ => h x⟩

def transport (e : U ≃ₗ[F] V) : (U ≃ₗ[F] U) ≃* (V ≃ₗ[F] V) where
  toFun g := (e.symm.trans g).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv g := by ext; simp
  right_inv g := by ext; simp
  map_mul' g h := by ext; simp

theorem pullback {B : U → F} {Q : V → F} (e : U ≃ₗ[F] V)
    (he : ∀ x, Q (e x) = B x)
    {K : Subgroup (V ≃ₗ[F] V)} (hK : ⁅group Q,group Q⁆ ≤ K)
    (p : K →* T) (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center K) :
    ∃ (L : Subgroup (U ≃ₗ[F] U)) (q : L →* T),
      ⁅group B,group B⁆ ≤ L ∧ Function.Surjective q ∧ q.ker ≤ Subgroup.center L := by
  let w := transport e
  let f := w.toMonoidHom
  let L := K.comap f
  let g := f.subgroupComap K
  have hg : Function.Injective g := f.subgroupComap_injective _ w.injective
  have hu : (group B).map f ≤ group Q := by
    rintro _ ⟨x,hx,rfl⟩
    apply (mem_group _ _).mpr
    intro y
    obtain ⟨y,rfl⟩ := e.surjective y
    change Q (e (x (e.symm (e y)))) = _
    rw [e.symm_apply_apply,he,he]
    exact (mem_group _ _).mp hx _
  have hl : ⁅group B,group B⁆ ≤ L := by
    apply Subgroup.map_le_iff_le_comap.mp
    rw [Subgroup.map_commutator]
    exact (Subgroup.commutator_mono hu hu).trans hK
  refine ⟨L,p.comp g,hl,hp.comp (f.subgroupComap_surjective _ w.surjective),?_⟩
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply hg
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp (hk (show g x ∈ p.ker from hx)) _

end GI.Orthogonal
