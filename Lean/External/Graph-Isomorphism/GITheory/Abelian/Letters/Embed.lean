module

public import GITheory.Abelian.Letters.Template

@[expose] public section

/-!
# Embedding alternating permutations and swapping even-sized blocks
-/

namespace GI.Abelian.Letters

open Equiv

section Embedding

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem sign_embedding (e : X ↪ Y) (g : Perm X) :
    Perm.sign (Perm.viaEmbeddingHom e g) = Perm.sign g := by
  exact @Perm.sign_extendDomain _ _ _ _ _ _ g _ (fun _ => Classical.propDecidable _)
    (Equiv.ofInjective e e.injective)

noncomputable def embed (e : X ↪ Y) : alternatingGroup X →* alternatingGroup Y where
  toFun g := ⟨Perm.viaEmbeddingHom e g.val,Perm.mem_alternatingGroup.mpr
    ((sign_embedding e g.val).trans (Perm.mem_alternatingGroup.mp g.property))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem embed_disjoint {Z : Type*} [Fintype Z] [DecidableEq Z]
    (e : X ↪ Y) (f : Z ↪ Y) (h : ∀ x y, e x ≠ f y)
    (u : alternatingGroup X) (v : alternatingGroup Z) :
    Commute (embed e u) (embed f v) := by
  apply Subtype.ext
  apply Perm.Disjoint.commute
  rw [Perm.disjoint_iff_disjoint_support,Finset.disjoint_left]
  intro x hx hy
  change x ∈ (Perm.viaEmbeddingHom e u.val).support at hx
  change x ∈ (Perm.viaEmbeddingHom f v.val).support at hy
  rw [Alternating.embedded_support] at hx hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,he⟩ := Finset.mem_map.mp hy
  exact h i j he.symm

theorem embed_conj (e f : X ↪ Y) (z : alternatingGroup Y) (h : ∀ i, z.val (e i) = f i)
    (g : alternatingGroup X) : MulAut.conj z (embed e g) = embed f g := by
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  ext y
  change z.val (g.val.viaEmbedding e y) = g.val.viaEmbedding f (z.val y)
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x,rfl⟩ := hy
    rw [Perm.viaEmbedding_apply,h,h,Perm.viaEmbedding_apply]
  · have hz : z.val y ∉ Set.range f := by
      rintro ⟨x,hx⟩
      exact hy ⟨x,z.val.injective ((h x).trans hx)⟩
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hy,Perm.viaEmbedding_apply_of_notMem _ _ _ hz]

theorem embed_injective (e : X ↪ Y) : Function.Injective (embed e) := by
  intro x y h
  exact Subtype.ext (Perm.viaEmbeddingHom_injective e (congrArg Subtype.val h))

theorem embed_comp {Z : Type*} [Fintype Z] [DecidableEq Z]
    (e : X ↪ Y) (f : Y ↪ Z) (u : alternatingGroup X) :
    embed f (embed e u) = embed (e.trans f) u := by
  apply Subtype.ext
  ext z
  change (u.val.viaEmbedding e).viaEmbedding f z = u.val.viaEmbedding (e.trans f) z
  by_cases h : z ∈ Set.range (e.trans f)
  · obtain ⟨x,rfl⟩ := h
    rw [Perm.viaEmbedding_apply]
    change (u.val.viaEmbedding e).viaEmbedding f (f (e x)) = f (e (u.val x))
    rw [Perm.viaEmbedding_apply,Perm.viaEmbedding_apply]
  rw [Perm.viaEmbedding_apply_of_notMem _ _ _ h]
  by_cases hf : z ∈ Set.range f
  · obtain ⟨y,rfl⟩ := hf
    rw [Perm.viaEmbedding_apply]
    have he : y ∉ Set.range e := by
      rintro ⟨x,rfl⟩
      exact h ⟨x,rfl⟩
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ he]
  exact Perm.viaEmbedding_apply_of_notMem _ _ _ hf

end Embedding

variable {n : ℕ}

def packing (n : ℕ) : Fin (n/6) × Fin 6 ↪ Fin n where
  toFun p := ⟨6*p.1.val+p.2.val,by omega⟩
  inj' := by
    intro p q h
    have he := congrArg Fin.val h
    dsimp at he
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def block (i : Fin (n/6)) : Fin 6 ↪ Fin n :=
  ⟨fun a => packing n (i,a), fun _ _ h => (Prod.mk.inj ((packing n).injective h)).2⟩

theorem block_disjoint {i j : Fin (n/6)} (h : i ≠ j) (a b : Fin 6) : block i a ≠ block j b :=
  fun he => h (Prod.mk.inj ((packing n).injective he)).1

noncomputable def move (f : Perm (Fin (n/6))) : alternatingGroup (Fin n) :=
  embed (packing n) ⟨prodCongrLeft (fun _ : Fin 6 => f),Perm.mem_alternatingGroup.mpr (by
    rw [Perm.sign_prodCongrLeft,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (pow_mul (Perm.sign f) 2 3).trans (by rw [Int.units_sq,one_pow]))⟩

theorem move_apply (f : Perm (Fin (n/6))) (i : Fin (n/6)) (a : Fin 6) :
    (move f).val (block i a) = block (f i) a :=
  Perm.viaEmbedding_apply (prodCongrLeft (fun _ : Fin 6 => f)) (packing n) (i,a)

end GI.Abelian.Letters
