module

public import GIReduce.Bound.Height.Detect.Letters

@[expose] public section

/-!
# Profile certificates without a list of subsets

A profile is represented by a pair of conjugates. Testing a renamed
profile only needs a forward inclusion, since a permutation preserves
its cardinality. Membership in the deduplicated list of candidates
is equivalent to membership for some admissible pair.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Profile

open GI.Height.Compute GI.Tables.Fixed.Recognition

variable {G : Type} [Group G] [DecidableEq G] (l : List G) (x y : G)

def point := l.toFinset.filter (Detect.tracks l x y)

theorem moved_mem (g z : G) :
    z ∈ Detect.rename.act (point l x y) g ↔
      ∃ t ∈ l, Detect.tracks l x y t ∧ (conjugate G).act t g = z := by
  change z ∈ (point l x y).map (MulAut.conj g⁻¹).toEquiv.toEmbedding ↔ _
  have ht (t : G) : (MulAut.conj g⁻¹).toEquiv.toEmbedding t =
      (conjugate G).act t g := by
    change g⁻¹ * t * g⁻¹⁻¹ = g⁻¹ * t * g
    rw [inv_inv]
  simp only [Finset.mem_map,point,Finset.mem_filter,List.mem_toFinset,ht,and_assoc]

theorem equal_moved (g h : G) :
    Detect.rename.act (point l x y) g = Detect.rename.act (point l x y) h ↔
      ∀ t ∈ l, Detect.tracks l x y t →
        ∃ r ∈ l, Detect.tracks l x y r ∧ (conjugate G).act r h = (conjugate G).act t g := by
  constructor
  · intro e t ht htr
    apply (moved_mem l x y h _).mp
    rw [← e]
    exact (moved_mem l x y g _).mpr ⟨t,ht,htr,rfl⟩
  intro hs
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨t,ht,htr,rfl⟩ := (moved_mem l x y g z).mp hz
    exact (moved_mem l x y h _).mpr (hs t ht htr)
  · simp only [Detect.rename,Sample.rename,Finset.card_map,le_refl]

theorem point_mem (p : Finset G) :
    p ∈ Detect.points l ↔ ∃ a ∈ l, ∃ b ∈ l, a*b ≠ b*a ∧ point l a b = p := by
  simp only [Detect.points,List.mem_dedup,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨hm,hne⟩,rfl⟩
    obtain ⟨ha,hb⟩ := List.mem_product.mp hm
    exact ⟨a,ha,b,hb,hne,rfl⟩
  rintro ⟨a,ha,b,hb,hne,rfl⟩
  exact ⟨(a,b),⟨List.mem_product.mpr ⟨ha,hb⟩,hne⟩,rfl⟩

theorem any_point (s : List G) (k : ℕ) :
    (Detect.points l).any (fun p => Detect.smallOrbit Detect.rename p s k) = true ↔
      ∃ a ∈ l, ∃ b ∈ l, a*b ≠ b*a ∧ Detect.smallOrbit Detect.rename (point l a b) s k = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,ht⟩
    obtain ⟨a,ha,b,hb,hne,rfl⟩ := (point_mem l p).mp hp
    exact ⟨a,ha,b,hb,hne,ht⟩
  rintro ⟨a,ha,b,hb,hne,ht⟩
  exact ⟨_,(point_mem l _).mpr ⟨a,ha,b,hb,hne,rfl⟩,ht⟩

end GI.RAM.First.Quartic.Inflation.Affine.Height.Profile
