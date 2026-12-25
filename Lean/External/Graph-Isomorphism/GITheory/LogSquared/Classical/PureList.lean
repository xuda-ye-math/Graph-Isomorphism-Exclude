module

public import GITheory.LogSquared.Classical.PureLines

@[expose] public section

/-!
# Ordered products of distinct lines need no further pruning
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module Submodule TensorProduct

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

noncomputable def products (E : Type*) [Field E] [Module E V] (s : List V) :
    List (V ⊗[E] V) :=
  (s.product s).map fun p => p.1 ⊗ₜ[E] p.2

theorem products_length (s : List V) : (products E s).length = s.length ^ 2 := by
  rw [products,List.length_map,pow_two]
  exact List.length_product s s

theorem products_mem {s : List V} {z : V ⊗[E] V} :
    z ∈ products E s ↔ ∃ x ∈ s, ∃ y ∈ s, x ⊗ₜ[E] y = z := by
  rw [products,List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨x,(List.mem_product.mp h).1,y,(List.mem_product.mp h).2,rfl⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  exact ⟨(x,y),List.mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem products_span {s : List V} (hs : Spans E s) : Spans E (products E s) := by
  have he : {z | z ∈ products E s} =
      Set.image2 (fun x y => TensorProduct.mk E V V x y) {x | x ∈ s} {x | x ∈ s} := by
    ext z
    exact products_mem
  unfold Spans
  rw [he,← Submodule.map₂_span_span,hs,map₂_mk_top_top_eq_top]

variable {J : Type*} [Group J] {Q : ProjectiveRight E J V} {s : List V} {b : ℕ}

theorem FullList.injective (h : FullList Q b s) :
    ∀ x ∈ s, ∀ y ∈ s, E ∙ x = E ∙ y → x = y :=
  (List.nodup_map_iff_inj_on (List.Nodup.of_map _ h.distinct)).mp h.distinct

theorem FullList.products_distinct (h : FullList Q b s) :
    (project E (products E s)).Nodup := by
  have hd : s.Nodup := List.Nodup.of_map _ h.distinct
  rw [project,products,List.map_map]
  apply List.Nodup.map_on _ (hd.product hd)
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
  obtain ⟨hx,hy⟩ := List.mem_product.mp hxy
  obtain ⟨hu,hv⟩ := List.mem_product.mp huv
  exact Prod.ext
    (h.injective x hx u hu (left_factor (h.nonzero x hx) (h.nonzero y hy) he))
    (h.injective y hy v hv (right_factor (h.nonzero x hx) (h.nonzero y hy) he))

end GI.LogSquared.Classical.Twist.Data

