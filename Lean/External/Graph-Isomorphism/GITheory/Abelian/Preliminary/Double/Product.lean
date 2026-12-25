module

public import GITheory.Abelian.Preliminary.Double.Fiber

@[expose] public section

/-!
# Doubled products and their preimages

The quotient denominator has independent components in the two copies
of the common-top group. Normality, generator formulas and the quotient
charge use this equality.
-/

namespace GI.Abelian.Preliminary.Double

open Subgroup

variable {G H Q I : Type*} [Group G] [Group H] [Group Q] (π : G →* Q)
    {K : I → Type} [∀ i, Group (K i)] (e : π.ker ≃* (∀ i, K i))
    (E : ∀ i, Subgroup (K i))

theorem product_eq :
    product (top π) (coordinates π e) (fun j => E (idx j)) =
      ((product π e E).prod (product π e E)).subgroupOf (Fiber π) := by
  ext x
  change _ ↔ x.val.1 ∈ product π e E ∧ x.val.2 ∈ product π e E
  constructor
  · intro hx
    obtain ⟨y,rfl,hy⟩ := (product_mem _ _ _).mp hx
    exact ⟨(product_iff _ _ _ (left π y)).mpr (fun i => hy (.inl i)),
      (product_iff _ _ _ (right π y)).mpr (fun i => hy (.inr i))⟩
  rintro ⟨hx,hy⟩
  obtain ⟨a,ha,hx⟩ := (product_mem _ _ _).mp hx
  obtain ⟨b,hb,hy⟩ := (product_mem _ _ _).mp hy
  refine (product_mem _ _ _).mpr ⟨join π a b,Subtype.ext (Prod.ext ha hb),?_⟩
  rintro (i|i)
  · exact hx i
  exact hy i

theorem product_normal [(product π e E).Normal] :
    (product (top π) (coordinates π e) (fun j => E (idx j))).Normal := by
  rw [product_eq]
  infer_instance

variable (θ : H →* Q) (q : H →* G) (hθ : θ = π.comp q)

theorem product_comap :
    (product (top π) (coordinates π e) (fun j => E (idx j))).comap (denote π θ q hθ) =
      (((product π e E).comap q).prod ((product π e E).comap q)).subgroupOf (Fiber θ) := by
  rw [product_eq]
  rfl

theorem denote_ker : (denote π θ q hθ).ker = (q.ker.prod q.ker).subgroupOf (Fiber θ) := by
  ext x
  constructor
  · intro hx
    have he := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  exact fun hx => MonoidHom.mem_ker.mpr (Subtype.ext (Prod.ext hx.1 hx.2))

end GI.Abelian.Preliminary.Double
