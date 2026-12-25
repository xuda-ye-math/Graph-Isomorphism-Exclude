module

public import GITheory.Abelian.Types.Available
public import GITheory.Bound.Intersection.Wreath

@[expose] public section

/-!
# A synchronized group of original lifts

Each label carries one element of the old cover. They all have the
same top. The outer permutation acts on labels through that top.
The carrier stores the top separately even in the empty-label case.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

def synchronized : Subgroup (Q × Wreath G (Index ρ H)) where
  carrier := {z | z.2.outer = (p.labels ρ).toPerm z.1 ∧ ∀ a, p.π (z.2.base a) = z.1}
  one_mem' := ⟨(map_one _).symm,fun _ => map_one _⟩
  mul_mem' := by
    rintro z w ⟨hz,hz'⟩ ⟨hw,hw'⟩
    exact ⟨by rw [Prod.snd_mul,Wreath.mul_outer,hz,hw,Prod.fst_mul,map_mul],
      fun a => by rw [Prod.snd_mul,Wreath.mul_base,map_mul,hz',hw']; rfl⟩
  inv_mem' := by
    rintro z ⟨hz,hz'⟩
    exact ⟨by rw [Prod.snd_inv,Wreath.inv_outer,hz,Prod.fst_inv,map_inv],
      fun a => by rw [Prod.snd_inv,Wreath.inv_base,map_inv,hz']; rfl⟩

def outer : p.synchronized ρ →* Q :=
  (MonoidHom.fst _ _).comp (p.synchronized ρ).subtype

def row (z : p.synchronized ρ) : Index ρ H → G := z.val.2.base

theorem row_top (z : p.synchronized ρ) (a : Index ρ H) : p.π (p.row ρ z a) = p.outer ρ z :=
  z.property.2 a

theorem row_label (z : p.synchronized ρ) (a : Index ρ H) :
    (action ρ H).act a (p.row ρ z a) = (p.labels ρ).act a (p.outer ρ z) := by
  rw [← p.labels_apply,p.row_top]

theorem row_mul (z w : p.synchronized ρ) (a : Index ρ H) :
    p.row ρ (z*w) a = p.row ρ z a * p.row ρ w ((p.labels ρ).act a (p.outer ρ z)) := by
  change (z.val.2 * w.val.2).base a = _
  rw [Wreath.mul_base,z.property.1,RightAction.inv_toPerm_apply]
  rfl

theorem row_one (a : Index ρ H) : p.row ρ 1 a = 1 := rfl

theorem synchronized_ext {z w : p.synchronized ρ} (hq : p.outer ρ z = p.outer ρ w)
    (hf : ∀ a, p.row ρ z a = p.row ρ w a) : z = w := by
  apply Subtype.ext
  refine Prod.ext hq (Wreath.ext (funext hf) ?_)
  rw [z.property.1,w.property.1]
  exact congrArg (p.labels ρ).toPerm hq

def pack (q : Q) (f : Index ρ H → G) (hf : ∀ a, p.π (f a) = q) : p.synchronized ρ :=
  ⟨(q,⟨f,(p.labels ρ).toPerm q⟩),rfl,hf⟩

def together : G →* p.synchronized ρ where
  toFun g := p.pack ρ (p.π g) (fun _ => g) (fun _ => rfl)
  map_one' := p.synchronized_ext ρ (map_one p.π) (fun _ => rfl)
  map_mul' g k := p.synchronized_ext ρ (map_mul p.π g k) (fun _ => rfl)

def separately : (Index ρ H → H) →* p.synchronized ρ where
  toFun f := p.pack ρ 1 (fun a => (f a).val) (fun a => (p.maps_one _).mpr (f a).property)
  map_one' := p.synchronized_ext ρ rfl fun _ => rfl
  map_mul' f h := p.synchronized_ext ρ (one_mul (1 : Q)).symm fun a => by
    rw [p.row_mul]
    change (f a).val * (h a).val = (f a).val * (h ((p.labels ρ).act a 1)).val
    rw [RightAction.act_one]

theorem separately_range : (p.separately ρ).range = (p.outer ρ).ker := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact MonoidHom.mem_ker.mpr rfl
  · intro z hz
    let f : Index ρ H → H := fun a =>
      ⟨_,(p.maps_one _).mp ((p.row_top ρ z a).trans (MonoidHom.mem_ker.mp hz))⟩
    exact ⟨f,p.synchronized_ext ρ (MonoidHom.mem_ker.mp hz).symm (fun _ => rfl)⟩

end GI.Abelian.Types.Projection
