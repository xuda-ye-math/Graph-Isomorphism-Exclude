module

public import GIReduce.Position.Batches.Derived
public import GITheory.Group.Sift.Pointwise
public import Mathlib.Data.List.Sublists

@[expose] public section

/-!
# Computing the small-support kernel

A slot has an anchor point whose stabilizer fixes the slot trivially.
For every candidate subset, fix all outside anchors, then compute the
terminal derived subgroup. Combining and compressing the lists gives
generators of the entire normal kernel. The scan visits at most 2^D sets
when the input lists the D slots without repetition.
-/

namespace GI.Position.Batches

variable {X : Type*} [DecidableEq X] (xs : List X) (t : ℕ)

def candidates : List (Finset X) :=
  (xs.sublists.map List.toFinset).filter fun I => decide (I.card ≤ t)

theorem candidates_length : (candidates xs t).length ≤ 2^xs.length := by
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map, List.length_sublists]

theorem candidates_iff (hx : ∀ x, x ∈ xs) (I : Finset X) : I ∈ candidates xs t ↔ I.card ≤ t := by
  rw [candidates, List.mem_filter, decide_eq_true_eq]
  refine and_iff_right ?_
  refine List.mem_map.mpr ⟨xs.filter (fun x => decide (x ∈ I)),
    List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext x
  simp [hx x]

variable {S P : Type*} [Group S] [Fintype P] [DecidableEq P]
  (ρ : RightAction S P) (anchor : X → P) (s : List S) (ps : List P)

def insideList (I : Finset X) : List S :=
  Sift.fastPointwise ρ ((xs.filter fun x => decide (x ∉ I)).map anchor) ps s

variable (D : Slots S X)
  (ha : ∀ x, D.idle x = ρ.stabilizer (anchor x))
  (hx : ∀ x, x ∈ xs) (hρ : Function.Injective ρ.toPerm) (hs : listGroup s = ⊤) (hp : ∀ p, p ∈ ps)

include ha hx hρ hs hp in
theorem insideList_correct (I : Finset X) :
    listGroup (insideList xs ρ anchor s ps I) = inside D I := by
  ext g
  rw [insideList, Sift.fastPointwise_correct _ _ _
    (Sift.isBase_of_faithful _ hρ _ (fun p => List.mem_append_right _ (hp p)) _),
    hs, and_iff_right (Subgroup.mem_top _), List.forall_mem_map]
  change _ ↔ ∀ x ∉ I, g ∈ D.idle x
  simp [ha, hx]

variable [DecidableEq S]

def allLists : List S :=
  (candidates xs t).flatMap fun I => terminalList ρ (insideList xs ρ anchor s ps I) ps

def kernelList : List S :=
  compressWith (Sift.fastMember ρ ps) (allLists xs t ρ anchor s ps)

include hρ hp in
theorem kernelList_length : (kernelList xs t ρ anchor s ps).length ≤
    Fintype.card P * Fintype.card P := by
  simpa only [kernelList, Nat.card_eq_fintype_card] using
    (Sift.fastCompress_correct ρ hρ ps hp (allLists xs t ρ anchor s ps)).2

include hρ hp in
theorem allLists_length : (allLists xs t ρ anchor s ps).length ≤
    2^xs.length * (Fintype.card P * Fintype.card P) := by
  let f := fun I => terminalList ρ (insideList xs ρ anchor s ps I) ps
  have h (l : List (Finset X)) : (l.flatMap f).length ≤
      l.length * (Fintype.card P * Fintype.card P) := by
    induction l with
    | nil => simp
    | cons I l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (terminalList_length ρ _ ps hρ hp)
  exact (h _).trans (Nat.mul_le_mul_right _ (candidates_length xs t))

variable [Fintype X]
include ha hx hρ hs hp

theorem allLists_le (L : Subgroup S) : listGroup (allLists xs t ρ anchor s ps) ≤ L ↔
    D.kernel t ≤ L := by
  let : Finite S := Finite.of_injective ρ.toPerm hρ
  have hb := card_le_degree_pow ρ hρ
  rw [Nat.card_eq_fintype_card (α := P)] at hb
  rw [kernel_le_iff _ D hb t L]
  have he (I : Finset X) : terminal (inside D I) (Fintype.card P * Fintype.card P) =
      listGroup (terminalList ρ (insideList xs ρ anchor s ps I) ps) := by
    rw [terminalList_correct ρ _ ps hρ hp, insideList_correct xs ρ anchor s ps D ha hx hρ hs hp]
  constructor
  · intro h I hi
    rw [he]
    apply (Subgroup.closure_le L).mpr
    intro x hxi
    exact h (Subgroup.subset_closure
      (List.mem_flatMap.mpr ⟨I,(candidates_iff xs t hx I).mpr hi,hxi⟩))
  · intro h
    apply (Subgroup.closure_le L).mpr
    intro x hxi
    obtain ⟨I,hi,hx'⟩ := List.mem_flatMap.mp (show x ∈ allLists xs t ρ anchor s ps from hxi)
    apply h I ((candidates_iff xs t hx I).mp hi)
    rw [he]
    exact Subgroup.subset_closure hx'

theorem kernelList_correct : listGroup (kernelList xs t ρ anchor s ps) = D.kernel t := by
  rw [kernelList, (Sift.fastCompress_correct ρ hρ ps hp _).1]
  have h := allLists_le xs t ρ anchor s ps D ha hx hρ hs hp
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

end GI.Position.Batches
