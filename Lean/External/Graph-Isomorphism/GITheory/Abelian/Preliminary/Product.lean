module

public import GITheory.Abelian.Preliminary.Direct.Restore

@[expose] public section

/-!
# Actual subgroups defined by products in the top kernel

Products are represented inside the denoted group. Normality of such a
product will be checked by transport, and the center is exactly the
product of the coordinate centers.
-/

namespace GI.Abelian.Preliminary

open Subgroup

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (U : ∀ i, Subgroup (K i))

def packed : (∀ i, ↥(U i)) →* G :=
  π.ker.subtype.comp (e.symm.toMonoidHom.comp
    (MonoidHom.pi fun i => (U i).subtype.comp (Pi.evalMonoidHom (fun j => ↥(U j)) i)))

theorem packed_injective : Function.Injective (packed π e U) := by
  intro x y h
  have h₀ : (fun i => (x i).val) = (fun i => (y i).val) :=
    e.symm.injective (π.ker.subtype_injective h)
  exact funext fun i => Subtype.ext (congrFun h₀ i)

def product : Subgroup G := (packed π e U).range

theorem product_mem {g : G} :
    g ∈ product π e U ↔ ∃ x : π.ker, x.val = g ∧ ∀ i, e x i ∈ U i := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e.symm (fun i => (x i).val),rfl,
      fun i => by rw [e.apply_symm_apply]; exact (x i).property⟩
  rintro ⟨x,rfl,hx⟩
  refine ⟨fun i => ⟨e x i,hx i⟩,?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply x)

theorem product_le : product π e U ≤ π.ker := by
  intro g hg
  obtain ⟨x,rfl,_⟩ := (product_mem π e U).mp hg
  exact x.property

theorem product_iff (x : π.ker) :
    x.val ∈ product π e U ↔ ∀ i, e x i ∈ U i := by
  rw [product_mem]
  constructor
  · rintro ⟨y,he,hy⟩
    rwa [← show y = x from Subtype.ext he]
  exact fun h => ⟨x,rfl,h⟩

theorem coordinate_central (x : π.ker) :
    x.val ∈ centralizer (product π e U : Set G) ↔
      ∀ i, e x i ∈ centralizer (U i : Set (K i)) := by
  classical
  rw [mem_centralizer_iff]
  constructor
  · intro h i
    apply mem_centralizer_iff.mpr
    intro y hy
    let a : ∀ j, ↥(U j) := Pi.mulSingle i (⟨y,hy⟩ : U i)
    let b := e.symm (fun j => (a j).val)
    have hc : b*x = x*b := Subtype.ext (h _ (show b.val ∈ product π e U from ⟨a,rfl⟩))
    have he := congrFun (congrArg e hc) i
    simpa only [map_mul,Pi.mul_apply,b,e.apply_symm_apply,a,Pi.mulSingle_eq_same] using he
  intro h g hg
  obtain ⟨b,rfl,hb⟩ := (product_mem π e U).mp hg
  have hc : b*x = x*b := by
    apply e.injective
    rw [map_mul,map_mul]
    exact funext fun i => mem_centralizer_iff.mp (h i) _ (hb i)
  exact congrArg Subtype.val hc

theorem center_product :
    product π e U ⊓ centralizer (product π e U : Set G) = product π e (Direct.centers U) := by
  ext g
  constructor
  · rintro ⟨hg,hc⟩
    obtain ⟨x,rfl,hx⟩ := (product_mem π e U).mp hg
    refine (product_iff π e _ x).mpr fun i =>
      ⟨⟨_,hx i⟩,mem_center_iff.mpr fun y => Subtype.ext ?_,rfl⟩
    exact mem_centralizer_iff.mp ((coordinate_central π e U x).mp hc i) _ y.property
  intro hg
  obtain ⟨x,rfl,hx⟩ := (product_mem π e _).mp hg
  refine ⟨(product_iff π e U x).mpr fun i => map_subtype_le _ (hx i),
    (coordinate_central π e U x).mpr ?_⟩
  intro i
  obtain ⟨z,hz,he⟩ := hx i
  rw [← he]
  exact mem_centralizer_iff.mpr fun y hy =>
    congrArg Subtype.val (mem_center_iff.mp hz ⟨y,hy⟩)

end GI.Abelian.Preliminary
