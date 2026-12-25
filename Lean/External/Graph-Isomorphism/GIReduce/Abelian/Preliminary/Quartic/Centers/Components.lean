module

public import GIReduce.Abelian.Preliminary.Quartic.Centers.Pairs

@[expose] public section

/-!
# Decomposition of the paired top kernel

The full aligned group has one row for each original row. Its diagonal
denominator is the product of the local diagonal denominators.
-/

namespace GI.Abelian.Preliminary.Centers

open Subgroup

variable {G Q I : Type*} [Group G] [Group Q]

def top (π : G →* Q) (Z : Subgroup G) [Z.Normal] :
    pairs (MonoidHom.id G) Z →* Q :=
  π.comp ((MonoidHom.fst G G).comp (pairs (MonoidHom.id G) Z).subtype)

theorem right (π : G →* Q) (Z : Subgroup G) [Z.Normal] (hZ : Z ≤ π.ker)
    (x : (top π Z).ker) : x.val.val.2 ∈ π.ker := by
  have h : x.val.val.1 * x.val.val.2⁻¹ ∈ π.ker := hZ ((mem_pairs _ _ _).mp x.val.property)
  have hx : π x.val.val.1 = 1 := x.property
  rw [MonoidHom.mem_ker,map_mul,map_inv,hx,one_mul,inv_eq_one] at h
  exact h

variable {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (E : ∀ i, Subgroup (K i))

variable [∀ i, (E i).Normal] [(product π e (Direct.centers E)).Normal]

local notation "Zs" => product π e (Direct.centers E)
local notation "Y" => pairs (MonoidHom.id G) Zs

def leftEntry (x : (top π Zs).ker) : π.ker := ⟨x.val.val.1,x.property⟩
def rightEntry (x : (top π Zs).ker) : π.ker :=
  ⟨x.val.val.2,right π Zs (product_le _ _ _) x⟩

abbrev row (i : I) := pairs (MonoidHom.id (K i)) (z (E i))

theorem row_iff (x y : π.ker) :
    (x.val,y.val) ∈ Y ↔ ∀ i, (e x i,e y i) ∈ row E i := by
  rw [mem_pairs]
  change (x * y⁻¹).val ∈ Zs ↔ _
  rw [product_iff,map_mul,map_inv]
  exact forall_congr' fun i => (mem_pairs (MonoidHom.id (K i)) (z (E i)) (e x i,e y i)).symm

def toRows : (top π Zs).ker →* (∀ i, row E i) where
  toFun x i :=
    ⟨(e (leftEntry π e E x) i,e (rightEntry π e E x) i),
      (row_iff π e E _ _).mp x.val.property i⟩
  map_one' := funext fun i => Subtype.ext (Prod.ext
    (congrFun (map_one e) i) (congrFun (map_one e) i))
  map_mul' x y := funext fun i => Subtype.ext (Prod.ext
    (congrFun (map_mul e (leftEntry π e E x) (leftEntry π e E y)) i)
    (congrFun (map_mul e (rightEntry π e E x) (rightEntry π e E y)) i))

theorem toRows_bijective : Function.Bijective (toRows π e E) := by
  constructor
  · intro x y h
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · exact congrArg Subtype.val (e.injective (show e (leftEntry π e E x) =
        e (leftEntry π e E y) from funext fun i => congrArg (fun a => a.val.1) (congrFun h i)))
    · exact congrArg Subtype.val (e.injective (show e (rightEntry π e E x) =
        e (rightEntry π e E y) from funext fun i => congrArg (fun a => a.val.2) (congrFun h i)))
  intro a
  obtain ⟨u,hu⟩ := e.surjective (fun i => (a i).val.1)
  obtain ⟨v,hv⟩ := e.surjective (fun i => (a i).val.2)
  have h : (u.val,v.val) ∈ Y := by
    rw [row_iff,hu,hv]
    exact fun i => (a i).property
  refine ⟨⟨⟨(u.val,v.val),h⟩,u.property⟩,funext fun i => Subtype.ext ?_⟩
  exact Prod.ext (congrFun hu i) (congrFun hv i)

noncomputable def decomposition :
    (top π Zs).ker ≃* (∀ i, row E i) :=
  MulEquiv.ofBijective (toRows π e E) (toRows_bijective π e E)

theorem decomposition_apply (x : (top π Zs).ker) (i : I) :
    (decomposition π e E x i).val =
      (e (leftEntry π e E x) i,e (rightEntry π e E x) i) := rfl

def rowDiag (i : I) : Subgroup (row E i) :=
  diag (MonoidHom.id (K i)) (z (E i)) (E i)

theorem product_eq_diag :
    product (top π Zs) (decomposition π e E) (rowDiag E) =
      diag (MonoidHom.id G) Zs (product π e E) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,rfl,hy⟩ := (product_mem _ _ _).mp h
    have hm (i : I) : e (leftEntry π e E y) i = e (rightEntry π e E y) i ∧
        e (leftEntry π e E y) i ∈ E i := (mem_diag _ _ _ _).mp (hy i)
    exact (mem_diag _ _ _ _).mpr ⟨congrArg Subtype.val (e.injective
      (funext fun i => (hm i).1)),(product_iff π e E _).mpr (fun i => (hm i).2)⟩
  intro h
  obtain ⟨hx,he⟩ := (mem_diag _ _ _ _).mp h
  let y : (top π Zs).ker := ⟨x,product_le π e E he⟩
  have heq : leftEntry π e E y = rightEntry π e E y := Subtype.ext hx
  refine (product_mem _ _ _).mpr ⟨y,rfl,fun i => (mem_diag _ _ _ _).mpr ?_⟩
  exact ⟨congrFun (congrArg e heq) i,(product_iff π e E (leftEntry π e E y)).mp he i⟩

end GI.Abelian.Preliminary.Centers
