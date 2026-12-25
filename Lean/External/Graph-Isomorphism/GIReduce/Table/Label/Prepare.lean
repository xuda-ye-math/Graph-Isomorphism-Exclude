module

public import GIReduce.Table.Label.Bound
public import GITheory.Table.Label.Intermediate
public import GITheory.Table.Subset.Domain

@[expose] public section

/-!
# Computing the generators for an intermediate restriction

Starting from T, stabilize the points of B in their natural order. After
each point, compress on the fixed faithful domain. Thus the next
Schreier list does not start with the product of the earlier lengths.
Join the result with M and compress once more.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    {R : Numbered d s G} (S : Scope R H) {M N T : Subgroup H}

def order (n : ℕ) : Subset.Domain (Fin n) := ⟨List.finRange n,List.nodup_finRange _,List.mem_finRange⟩

namespace Name

def shorten (m : Name M) : Name M :=
  ⟨Fibers.compress S.base m.gens,(Fibers.compress_exact _ _).trans m.generated⟩

def join (m : Name M) (n : Name N) : Name (M ⊔ N) :=
  (Name.mk (M := M ⊔ N) (m.gens ++ n.gens) (by rw [listGroup_append,m.generated,n.generated])).shorten S

theorem shorten_length (m : Name M) : (m.shorten S).gens.length ≤ s ^ 2 :=
  Fibers.compress_length _ _

theorem join_length (m : Name M) (n : Name N) : (m.join S n).gens.length ≤ s ^ 2 :=
  Fibers.compress_length _ _

variable (ρ : RightAction H (Fin n))

def fixPoints : List (Fin n) → List H → List H
  | [], l => l
  | x :: xs, l => fixPoints xs (Fibers.compress S.base (Sift.stabilizerList ρ x l))

theorem fixPoints_iff (xs : List (Fin n)) (l : List H) (g : H) :
    g ∈ listGroup (fixPoints S ρ xs l) ↔ g ∈ listGroup l ∧ ∀ x ∈ xs, ρ.act x g = x := by
  induction xs generalizing l with
  | nil => simp [fixPoints]
  | cons x xs ih =>
    rw [fixPoints,ih,Fibers.compress_exact,Sift.stabilizerList_correct,Subgroup.mem_inf,
      ρ.mem_stabilizer,List.forall_mem_cons,and_assoc]

theorem fixPoints_length (xs : List (Fin n)) (l : List H) (hl : l.length ≤ s ^ 2) :
    (fixPoints S ρ xs l).length ≤ s ^ 2 := by
  induction xs generalizing l with
  | nil => exact hl
  | cons x xs ih => exact ih _ (Fibers.compress_length _ _)

variable (B : Finset (Fin n)) (t : Name T)

def restrict : Name (T ⊓ ρ.atPoints B) where
  gens := fixPoints S ρ ((order n).inside B) (t.shorten S).gens
  generated := by
    ext g
    rw [fixPoints_iff,(t.shorten S).generated,Subgroup.mem_inf,ρ.mem_atPoints]
    simp only [Subset.Domain.mem_inside]

theorem restrict_length : (t.restrict S ρ B).gens.length ≤ s ^ 2 :=
  fixPoints_length _ _ _ _ (t.shorten_length S)

def intermediate (m : Name M) : Name (middle ρ B M T) := (t.restrict S ρ B).join S m

theorem intermediate_length (m : Name M) : (t.intermediate S ρ B m).gens.length ≤ s ^ 2 :=
  join_length _ _ _

end Name

end GI.Tables.Label
