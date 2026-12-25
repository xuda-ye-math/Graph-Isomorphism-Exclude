module

public import GITheory.LogSquared.Classical.PureList

@[expose] public section

/-!
# Simultaneous projective action on all ordered products
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module Submodule TensorProduct

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable {J : Type*} [Group J] {Q : ProjectiveRight E J V} {s : List V} {b : ℕ}

theorem FullList.acted (h : FullList Q b s) {x : V} (hx : x ∈ s) (j : J) :
    ∃ y ∈ s, E ∙ y = E ∙ Q.act j x := by
  have he := h.invariant (E ∙ x) (List.mem_map_of_mem (f := fun z => E ∙ z) hx) j
  rw [line_move] at he
  exact List.mem_map.mp he

theorem FullList.square (h : FullList Q b s) :
    FullList (squareRight Q) (b^2) (products E s) := by
  refine ⟨(products_length _).le.trans (Nat.pow_le_pow_left h.size _),?_,
    h.products_distinct,products_span h.spans,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := products_mem.mp hz
    exact pure_nonzero (h.nonzero x hx) (h.nonzero y hy)
  intro L hL j
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hL
  obtain ⟨x,hx,y,hy,rfl⟩ := products_mem.mp hz
  obtain ⟨u,hu,heu⟩ := h.acted hx j
  obtain ⟨v,hv,hev⟩ := h.acted hy j
  rw [line_move]
  refine List.mem_map.mpr ⟨u ⊗ₜ[E] v,products_mem.mpr ⟨u,hu,v,hv,rfl⟩,?_⟩
  change E ∙ (u ⊗ₜ[E] v) = E ∙ TensorProduct.congr (Q.act j) (Q.act j) (x ⊗ₜ[E] y)
  rw [congr_tmul]
  exact pure_line heu hev

theorem FullList.fourth (h : FullList Q b s) :
    FullList (squareRight (squareRight Q)) (b^4) (products E (products E s)) := by
  have H := h.square.square
  rw [← pow_mul] at H
  exact H

end GI.LogSquared.Classical.Twist.Data

