module

public import GIReduce.Graph.Recovery.Rows

@[expose] public section

/-!
# Fixed-width tables for the two output lists

A failed comparison contributes the identity. Below the diagonal we
may obtain additional symmetries without a prefix guarantee. Only
the upper triangle is needed in the subgroup containment proof.
-/

namespace GI.Recovery

open Gadget

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {i y : Fin n}

abbrev Square (G : SimpleGraph (Fin n)) := ∀ i y : Fin n, Reply G i y

def entry (a : Reply G i y) : Equiv.Perm (Fin n) := (read a).getD 1

def listing (a : Square G) :=
  (List.ofFn fun i => List.ofFn fun y => entry (a i y)).flatten

theorem label_read (p : Equiv.Perm (Fin (order n (i.val+1))))
    (h : Correct (numbered G (source i)) (numbered G (target i y)) (some p))
    (x : Fin n) :
    (p (index (m := i.val+1) (Vertex.base x))).val = (entry (G := G) (i := i) (y := y) ⟨some p,h⟩ x).val :=
  read_index (isoOfCorrect h) x

theorem entry_mem (a : Reply G i y) : entry a ∈ autGroup G := by
  rcases a with ⟨_ | p,h⟩
  · exact (autGroup G).one_mem
  · exact restrict_correct (transfer (isoOfCorrect h))

theorem listing_length (a : Square G) : (listing a).length = n*n := by
  simp [listing,List.length_flatten,List.map_ofFn,Function.comp_def]

theorem listing_mem (a : Square G) (p : Equiv.Perm (Fin n)) :
    p ∈ listing a ↔ ∃ i y, entry (a i y) = p := by
  simp [listing]

theorem listing_generates (a : Square G) : GeneratesAut G (listing a) := by
  let u : Replies G := fun i y _ => a i y
  let K := Subgroup.closure {p | p ∈ listing a}
  have lower : autGroup G ≤ K := by
    apply (table_exact u).generate
    intro i y p hp
    apply Subgroup.subset_closure
    apply (listing_mem a p).mpr
    by_cases h : i ≤ y
    · have hit : read (a i y) = some p := by simpa [table,u,h] using hp
      exact ⟨i,y,by rw [entry,hit]; rfl⟩
    · simp [table,h] at hp
  have upper : K ≤ autGroup G := by
    apply (Subgroup.closure_le _).mpr
    intro p hp
    obtain ⟨i,y,rfl⟩ := (listing_mem a p).mp hp
    exact entry_mem _
  refine ⟨?_,fun p => ⟨fun hp => upper hp, fun hp => lower hp⟩⟩
  rw [listing_length,pow_two]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)

theorem listing_full {p : Option (Equiv.Perm (Fin n))}
    (h : Correct G H p) (a : Square G) (b : Square H) :
    FullCorrect G H (p,listing a,listing b) :=
  ⟨h,listing_generates a,listing_generates b⟩

end GI.Recovery
