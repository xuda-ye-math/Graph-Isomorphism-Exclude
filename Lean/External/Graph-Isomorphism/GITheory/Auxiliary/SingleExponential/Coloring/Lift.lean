module

public import GITheory.Auxiliary.SingleExponential.Coloring.Refine
public import GITheory.Abelian.Letters.Embed

@[expose] public section

/-!
# Lifting oriented colorings to representatives

One bit singles out the chosen representatives from unused letters.
Once that set is invariant, its action agrees with the quotient action.
The parity of each lifted color class is unchanged by the embedding.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv GI.Position.Batches.Mixed

variable {X Y : Type*} (e : Y ↪ X) (c : Paint Y)

open scoped Classical in
noncomputable def transfer : Paint X :=
  fun x => if h : x ∈ Set.range e then true :: c h.choose else []

@[simp] theorem transfer_at (y : Y) : transfer e c (e y) = true :: c y := by
  have h : e y ∈ Set.range e := ⟨y,rfl⟩
  simp [transfer,h]

theorem transfer_out {x : X} (h : x ∉ Set.range e) : transfer e c x = [] := by
  simp [transfer,h]

variable [Fintype X] [Fintype Y]

theorem transfer_cost : cost (transfer e c) = cost c + Fintype.card Y := by
  unfold cost
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun x _ hx => by
    have h : x ∉ Set.range e := by
      rintro ⟨y,rfl⟩
      exact hx (Finset.mem_map_of_mem e (Finset.mem_univ y))
    rw [transfer_out _ _ h]
    rfl),Finset.sum_map]
  simp [Finset.sum_add_distrib]

variable [DecidableEq X] [DecidableEq Y] {e c} {g : Perm X} {u : Perm Y}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem align (h : Preserves (transfer e c) g) (p : X → Y)
    (hl : Function.LeftInverse p e) (ha : ∀ x, p (g x) = u (p x)) :
    ∀ y, g (e y) = e (u y) := by
  intro y
  have he : g (e y) ∈ Set.range e := by
    by_contra hn
    have := h (e y)
    rw [transfer_out _ _ hn,transfer_at] at this
    contradiction
  obtain ⟨z,hz⟩ := he
  have hm := ha (e y)
  rw [← hz,hl z,hl y] at hm
  rw [← hz,hm]

theorem transfer_le (h : g ∈ oriented (transfer e c)) (ha : ∀ y, g (e y) = e (u y)) :
    u ∈ oriented c := by
  have he : Preserves c u := fun y => by
    have := preserves h (e y)
    rwa [ha,transfer_at,transfer_at,List.cons.injEq,and_iff_right rfl] at this
  refine mem_oriented.mpr ⟨he,fun y => ?_⟩
  let B := part c y
  let A := part (transfer e c) (e y)
  have hA : Stable g A := (preserves h).stable (e y)
  have hB : Stable u B := he.stable y
  have hmask : mask g A hA = Perm.viaEmbeddingHom e (mask u B hB) := by
    ext x
    rw [Perm.viaEmbeddingHom_apply]
    by_cases hx : x ∈ Set.range e
    · obtain ⟨z,rfl⟩ := hx
      have hb : e z ∈ A ↔ z ∈ B := by simp [A,B]
      rw [Perm.viaEmbedding_apply]
      by_cases hz : z ∈ B
      · rw [mask_in _ hz,mask_in _ (hb.mpr hz),ha]
      rw [mask_out _ hz,mask_out _ (mt hb.mp hz)]
    have hx' : x ∉ A := by simp [A,transfer_out e c hx]
    rw [mask_out _ hx',Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
  have hk : Perm.sign (mask g A hA) = 1 := (mem_oriented.mp h).choose_spec (e y)
  rwa [hmask,GI.Abelian.Letters.sign_embedding] at hk

end GI.Auxiliary.SingleExponential.Coloring
