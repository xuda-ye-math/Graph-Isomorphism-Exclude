module

public import GITheory.Group.Height.Outer.Geck.Diagram.Quotient.Inside
public import GITheory.Group.Height.Outer.Geck.Diagram.Quotient.Product

@[expose] public section

/-!
# Cells and opposite groups after restriction

The two unipotent factors already lie in the root subgroup. Therefore
the middle factor of a cell representing an element of this subgroup
lies there as well. A conjugation in the full fixed group can also be
performed inside the root subgroup by removing the torus factor.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι)
  (h : D.ActionLaws) {F : Subgroup G} (fixed : D.Fixed F)

include fixed

theorem inside_cells (K : Subgroup G) (hk : D.roots ≤ K) (hl : K ≤ F) :
    (D.inside K).Cells := by
  intro x
  obtain ⟨u,hu,n,hn,v,hv,he⟩ := fixed.cells x.val (hl x.property)
  have hu' := hk (D.U_le_roots hu)
  have hv' := hk (D.U_le_roots hv)
  have hn' := K.mul_mem (K.inv_mem hu') (K.mul_mem x.property (K.inv_mem hv'))
  rw [he,mul_inv_cancel_right,inv_mul_cancel_left] at hn'
  refine ⟨⟨u,hu'⟩,?_,⟨n,hn'⟩,hn,⟨v,hv'⟩,?_,Subtype.ext he⟩
  · rw [D.inside_U K hk]
    exact hu
  rw [D.inside_U K hk]
  exact hv

include h

theorem roots_conjugate (conj : ∃ g ∈ F, conjSub g D.U = D.opposite) :
    ∃ g ∈ D.roots, conjSub g D.U = D.opposite := by
  obtain ⟨g,hg,he⟩ := conj
  obtain ⟨r,hr,d,hd,rfl⟩ := D.fixed_product h fixed hg
  have hn : d ∈ normalizer D.U :=
    D.forgetSimple.H_normalizes_U (D.laws_of_action h) hd
  rw [conjSub_mul,conjSub_eq_self hn] at he
  exact ⟨r,hr,he⟩

theorem fixed_normalizer (sep : D.Separated) {x : G} (hx : x ∈ F)
    (hn : x ∈ normalizer D.U) : ∃ u ∈ D.U, ∃ d ∈ D.H, x = u*d := by
  obtain ⟨u,hu,m,hm,v,hv,rfl⟩ := fixed.cells x hx
  have h₁ := mul_mem hn (inv_mem (D.U.le_normalizer hv))
  rw [mul_inv_cancel_right] at h₁
  have h₂ := mul_mem (inv_mem (D.U.le_normalizer hu)) h₁
  rw [inv_mul_cancel_left] at h₂
  let h' := D.laws_of_action h
  have hd : m ∈ D.H :=
    (D.forgetSimple.representative_normalizes h' sep ⟨m,hm⟩).mp h₂
  exact (D.forgetSimple.mem_B h').mp
    (D.B.mul_mem (D.B.mul_mem (mem_sup_left hu) (mem_sup_right hd)) (mem_sup_left hv))

end GI.Geck.Bruhat.Datum
