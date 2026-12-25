module

public import GITheory.Bound.Cyclic.Powers
public import GITheory.Group.Services.Search.Prime

@[expose] public section

/-!
# A small proper step in a bounded cyclic image

For a prime divisor of the cyclic image order, append generator
powers to a generating list of the kernel. This produces a proper
subgroup of index at most the prime. The bound on the prime uses
the composition factors of the image only.
-/

namespace GI.Vector.Affine.Digit

open Subgroup GI.Faithful

variable {G A : Type} [Group G] [Group A] {d ℓ : ℕ}

theorem prime_le (h : GammaHat d A) (hp : ℓ.Prime) (hd : ℓ ∣ Nat.card A) : ℓ ≤ d := by
  have := h.1
  have : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' ℓ hd
  have he := (Nat.card_zpowers g).trans hg
  have := isSimpleGroup_of_prime_card he
  obtain ⟨f,hf⟩ := (h.subgroup (zpowers g)).simple
  have h' := card_dvd_of_injective f hf
  rw [he,Nat.card_perm,Nat.card_fin] at h'
  exact hp.dvd_factorial.mp h'

variable (f : G →* A) [IsCyclic f.range] (s b : List G)

def generators (s b : List G) (ℓ : ℕ) := (s.map fun g => g^ℓ) ++ b

theorem generated (hs : listGroup s = ⊤) (hb : listGroup b = f.ker) (ℓ : ℕ) :
    listGroup (generators s b ℓ) =
      (Powers.group (⊤ : Subgroup f.range) ℓ).comap f.rangeRestrict := by
  have hm : listGroup (s.map f.rangeRestrict) = ⊤ := by
    rw [listGroup_map,hs,map_top_of_surjective _ f.rangeRestrict_surjective]
  have hd : (s.map f.rangeRestrict).map (fun x => x^ℓ) =
      (s.map fun g => g^ℓ).map f.rangeRestrict := by
    simp only [List.map_map,Function.comp_def,map_pow]
  rw [generators,listGroup_append,hb,← Powers.generated _ ℓ _ hm,hd,listGroup_map,comap_map_eq,
    MonoidHom.ker_rangeRestrict]

variable [Finite G]

theorem index (hs : listGroup s = ⊤) (hb : listGroup b = f.ker) (hp : ℓ.Prime) :
    (listGroup (generators s b ℓ)).index ≤ ℓ := by
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  rw [generated f s b hs hb ℓ,index_comap_of_surjective _ f.rangeRestrict_surjective]
  simpa only [index_top,mul_one] using Powers.index (⊤ : Subgroup f.range) ℓ hp.pos

theorem proper (hs : listGroup s = ⊤) (hb : listGroup b = f.ker)
    (hp : ℓ.Prime) (hd : ℓ ∣ Nat.card f.range) :
    listGroup (generators s b ℓ) ≠ ⊤ := by
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have : Fact ℓ.Prime := ⟨hp⟩
  intro ht
  rw [generated f s b hs hb ℓ] at ht
  have h := comap_injective f.rangeRestrict_surjective (ht.trans (comap_top _).symm)
  have he : Function.Surjective (fun x : f.range => x ^ ℓ) := by
    intro y
    obtain ⟨x,_,hx⟩ := h.ge (Subgroup.mem_top y)
    exact ⟨x,hx⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' ℓ hd
  have h1 : g = 1 := Finite.injective_iff_surjective.mpr he
    ((hg ▸ pow_orderOf_eq_one g : g ^ ℓ = 1).trans (one_pow _).symm)
  exact hp.ne_one (hg.symm.trans (orderOf_eq_one_iff.mpr h1))

end GI.Vector.Affine.Digit
