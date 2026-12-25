module

public import GITheory.Group.Simple.Alternating.Stabilizer
public import GITheory.Group.Simple.Subnormal

@[expose] public section

/-!
# The even permutations outside a retained set

The complementary subgroup is intrinsic under arbitrary relabeling.
In the allowed sizes it is perfect, including the empty complement.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating

open Equiv

variable {Ω Δ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Δ] [DecidableEq Δ]

abbrev unused (B : Finset Ω) := GI.Alternating.onLetters Bᶜ

theorem mem_unused (B : Finset Ω) (g : alternatingGroup Ω) :
    g ∈ unused B ↔ ∀ x ∈ B, g.val x = x := by
  rw [GI.Alternating.mem_onLetters]
  exact ⟨fun h x hx => Perm.notMem_support.mp
    (fun hm => Finset.mem_compl.mp (h hm) hx), fun h x hx =>
      Finset.mem_compl.mpr fun hm => Perm.mem_support.mp hx (h _ hm)⟩

theorem unused_map (B : Finset Ω) (e : Ω ≃ Δ) (g : alternatingGroup Ω) :
    e.altCongrHom g ∈ unused (B.map e.toEmbedding) ↔ g ∈ unused B := by
  rw [mem_unused,mem_unused]
  constructor
  · intro h x hx
    have he := h (e x) (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
    rwa [altCongrHom_apply_coe,permCongr_apply,symm_apply_apply,e.injective.eq_iff] at he
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    simp only [altCongrHom_apply_coe,permCongr_apply,coe_toEmbedding,
      symm_apply_apply,h y hy]

theorem perfect (B : Finset Ω) (h : B.card = Nat.card Ω ∨ B.card + 5 ≤ Nat.card Ω) :
    Group.IsPerfect (unused B) := by
  rw [Nat.card_eq_fintype_card] at h
  rcases h with hz | hm
  · have he : B = Finset.univ := Finset.eq_univ_of_card B hz
    have hbot : unused B = ⊥ := by
      apply bot_unique
      intro g hg
      exact Subtype.ext (Perm.ext fun x => (mem_unused B g).mp hg x (by rw [he]; simp))
    rw [hbot]
    infer_instance
  · have hc : 5 ≤ Nat.card (Fin Bᶜ.card) := by
      rw [Nat.card_fin,Finset.card_compl]
      omega
    have := GI.Alternating.perfect hc
    let e := GI.Alternating.onLettersEquiv Bᶜ rfl
    exact Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective

end GI.Vector.Coordinates.Alternating
