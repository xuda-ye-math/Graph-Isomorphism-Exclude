module

public import GITheory.Abelian.Types.Available
public import GITheory.Bound.Intersection.Wreath

@[expose] public section

/-!
# Synchronized lifts of a compatible table

These statements apply both to linear isotypic components and to the
coarser rows of an affine system. The action on row labels is supplied
as an action of the available top.
-/

namespace GI.Abelian.Types.Projection

structure Rows {G : Type*} [Group G] {H : Subgroup G}
    {Q : Type*} [Group Q] (p : Projection H Q) (I : Type*) where
  action : RightAction Q I
  table : Table G I
  compatible : Compatible (action.comap p.π) table

end GI.Abelian.Types.Projection

namespace GI.Abelian.Types.Projection.Rows

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} (S : p.Rows I)

def group : Subgroup (Q × Wreath G I) where
  carrier := {z | z.2.outer = S.action.toPerm z.1 ∧ ∀ i, p.π (z.2.base i) = z.1}
  one_mem' := ⟨(map_one _).symm,fun _ => map_one _⟩
  mul_mem' := by
    rintro z w ⟨hz,hz'⟩ ⟨hw,hw'⟩
    exact ⟨by rw [Prod.snd_mul,Wreath.mul_outer,hz,hw,Prod.fst_mul,map_mul],
      fun i => by rw [Prod.snd_mul,Wreath.mul_base,map_mul,hz',hw']; rfl⟩
  inv_mem' := by
    rintro z ⟨hz,hz'⟩
    exact ⟨by rw [Prod.snd_inv,Wreath.inv_outer,hz,Prod.fst_inv,map_inv],
      fun i => by rw [Prod.snd_inv,Wreath.inv_base,map_inv,hz']; rfl⟩

def outer : S.group →* Q := (MonoidHom.fst _ _).comp S.group.subtype

def atRow (z : S.group) (i : I) : G := z.val.2.base i

theorem atRow_top (z : S.group) (i : I) : p.π (S.atRow z i) = S.outer z := z.property.2 i

theorem atRow_mul (z w : S.group) (i : I) :
    S.atRow (z*w) i = S.atRow z i * S.atRow w (S.action.act i (S.outer z)) := by
  change (z.val.2 * w.val.2).base i = _
  rw [Wreath.mul_base,z.property.1,RightAction.inv_toPerm_apply]
  rfl

theorem atRow_inv (z : S.group) (i : I) :
    S.atRow z⁻¹ i = (S.atRow z (S.action.act i (S.outer z)⁻¹))⁻¹ := by
  change z.val.2⁻¹.base i = _
  rw [Wreath.inv_base,z.property.1,RightAction.toPerm_apply]
  rfl

theorem atRow_one (i : I) : S.atRow 1 i = 1 := rfl

theorem group_ext {z w : S.group} (hq : S.outer z = S.outer w)
    (hf : ∀ i, S.atRow z i = S.atRow w i) : z = w := by
  apply Subtype.ext
  refine Prod.ext hq (Wreath.ext (funext hf) ?_)
  rw [z.property.1,w.property.1]
  exact congrArg S.action.toPerm hq

def pack (q : Q) (f : I → G) (hf : ∀ i, p.π (f i) = q) : S.group :=
  ⟨(q,⟨f,S.action.toPerm q⟩),rfl,hf⟩

def together : G →* S.group where
  toFun g := S.pack (p.π g) (fun _ => g) (fun _ => rfl)
  map_one' := S.group_ext (map_one p.π) (fun _ => rfl)
  map_mul' g k := S.group_ext (map_mul p.π g k) (fun _ => rfl)

def separately : (I → H) →* S.group where
  toFun f := S.pack 1 (fun i => (f i).val) (fun i => (p.maps_one _).mpr (f i).property)
  map_one' := S.group_ext rfl fun _ => rfl
  map_mul' f h := S.group_ext (one_mul (1 : Q)).symm fun i => by
    rw [S.atRow_mul]
    change (f i).val * (h i).val = (f i).val * (h (S.action.act i 1)).val
    rw [RightAction.act_one]

theorem separately_range : S.separately.range = S.outer.ker := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact MonoidHom.mem_ker.mpr rfl
  · intro z hz
    let f : I → H := fun i =>
      ⟨_,(p.maps_one _).mp ((S.atRow_top z i).trans (MonoidHom.mem_ker.mp hz))⟩
    exact ⟨f,S.group_ext (MonoidHom.mem_ker.mp hz).symm (fun _ => rfl)⟩

def single [DecidableEq I] (i : I) : H →* S.group :=
  S.separately.comp (MonoidHom.mulSingle (fun _ => H) i)

end GI.Abelian.Types.Projection.Rows
