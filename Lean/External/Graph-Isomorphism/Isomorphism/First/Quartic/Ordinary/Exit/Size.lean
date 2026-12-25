module

public import Isomorphism.First.Quartic.First.Short
public import GIReduce.Table.Encoding

@[expose] public section

/-!
# Size of the complete ordinary frame word

No pointwise hypothesis on the lifts is needed. Every installed
row contains the original generator list and the relation list,
with two permutations per entry. The frame already bounds both
the number of rows and the generator count.
-/

namespace GI.Quartic.Large

open GI.RAM GI.RAM.FrameTable GI.Faithful

variable {d : ℕ} {j : Internal d} (F : Ordinary.Frame j)

theorem shortKey_bound :
    (Promotion.key F.owner).length ≤ j.measure+1 + (j.measure+j.measure^2) := by
  have hm := F.count.trans j.header.1
  rw [Promotion.key,List.length_append,Codec.nat_length,sq]
  exact Nat.add_le_add (Nat.add_le_add_right hm 1)
    ((owners_length F.owner).trans
      (Nat.add_le_add j.header.1 (Nat.mul_le_mul j.degree_le_measure hm)))

theorem lookup_count (i : Fin F.m) :
    (lookupList F i).length ≤ j.measure^2+j.measure := by
  have hg : F.roots.length = F.generators.length := by
    simpa only [roots,List.length_map] using (congrArg List.length (roots_eq F)).symm
  have hr : F.rels.length = j.cover.relations.length := by
    simpa only [relations,List.length_map] using (congrArg List.length (relations_eq F)).symm
  rw [lookup_eq,List.length_append,List.length_map,List.length_map,hg,hr]
  exact Nat.add_le_add F.short j.header.2.2

private def rowBudget (n : ℕ) := n^2+n+1 + (n^2+n)*(2*n^2)

private theorem lookup_bound (i : Fin F.m) :
    (((Codec.permutation j.degree).pair (Codec.permutation j.degree)).list.put
      (lookupList F i)).length ≤ rowBudget j.measure := by
  have h := lookup_count F i
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add_right h 1)
    (Nat.mul_le_mul_right (2*j.measure^2) h))
  apply Codec.list_length_le
  intro x _
  change ((Codec.permutation j.degree).put x.1 ++ (Codec.permutation j.degree).put x.2).length ≤ _
  rw [List.length_append,two_mul]
  exact Nat.add_le_add (Tables.Size.permutation j.header.1 _) (Tables.Size.permutation j.header.1 _)

private theorem vector_bound :
    (installedVector F).length ≤ j.measure+1+j.measure*rowBudget j.measure := by
  have hm := F.count.trans j.header.1
  let c := ((Codec.permutation j.degree).pair (Codec.permutation j.degree)).list
  exact (c.vector_length_le (lookupList F) (rowBudget j.measure) (lookup_bound F)).trans
    (Nat.add_le_add (Nat.add_le_add_right hm 1) (Nat.mul_le_mul_right _ hm))

private theorem total {n : ℕ} (h : 16 ≤ n) :
    2*(n+1+(n+n^2))+2*(n+1+n*rowBudget n)+n+2 ≤ n^6 := by
  have h₂ := Nat.mul_le_mul_right n h
  have h₃ := Nat.mul_le_mul_right (n^2) h
  have h₄ := Nat.mul_le_mul_right (n^3) h
  have h₅ := Nat.mul_le_mul_right (n^4) h
  have h₆ := Nat.mul_le_mul_right (n^5) h
  unfold rowBudget
  ring_nf at h₂ h₃ h₄ h₅ h₆ ⊢
  omega

theorem shortWord_bound : (shortWord F).length ≤ j.measure^6 := by
  rw [shortWord,Promotion.wrap_length]
  have hp : j.payload.encode.length ≤ j.measure := Nat.le_add_left _ _
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (shortKey_bound F)) (Nat.mul_le_mul_left 2 (vector_bound F))) hp) 2).trans
      (total j.min_measure)

end GI.Quartic.Large

