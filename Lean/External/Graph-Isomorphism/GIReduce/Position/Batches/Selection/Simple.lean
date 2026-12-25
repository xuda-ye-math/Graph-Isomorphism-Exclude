module

public import GIReduce.Position.Batches.Selection.Listed

@[expose] public section

/-!
# A simple quotient of a listed nontrivial group

Scan the elements in order, adjoining each conjugacy class whose addition
leaves a proper subgroup. A normal overgroup contains each conjugacy class
of each of its elements, so the resulting quotient is simple.
-/

namespace GI.Position.Batches.Selection

namespace Scan

variable {G : Type*} [Group G] (xs : List G) (hx : ∀ x, x ∈ xs)

def conjugates (x : G) := xs.map fun a => a*x*a⁻¹

include hx in
theorem conjugates_generate (x : G) :
    listGroup (conjugates xs x) = Subgroup.normalClosure {x} := by
  apply congrArg Subgroup.closure
  ext g
  simp only [conjugates,Set.mem_ofPred_eq,List.mem_map,Group.mem_conjugatesOfSet_iff,
    Set.mem_singleton_iff,exists_eq_left,isConj_iff,hx,true_and]

variable [Fintype G] [DecidableEq G]

def seek := run (conjugates xs) proper xs []

abbrev kernel := listGroup (seek xs)

theorem seek_length : (seek xs).length ≤ xs.length * xs.length := by
  simpa [seek] using length (conjugates xs) proper xs [] xs.length
    (by intro x; simp [conjugates])

include hx

theorem normal : (kernel xs).Normal := by
  apply invariant _ _ Subgroup.Normal
  · intro x
    rw [conjugates_generate xs hx]
    infer_instance
  · intro A B _ _
    infer_instance
  · simp only [listGroup,List.not_mem_nil,Set.ofPred_false,Subgroup.closure_empty]
    infer_instance

theorem maximal_normal (B : Subgroup G) [B.Normal] (hp : B ≠ ⊤) (h : kernel xs ≤ B) :
    B = kernel xs := by
  have hg (x : G) : x ∈ listGroup (conjugates xs x) := by
    rw [conjugates_generate xs hx]
    exact Subgroup.subset_normalClosure (Set.mem_singleton x)
  have hb (x : G) (hxb : x ∈ B) : listGroup (conjugates xs x) ≤ B := by
    rw [conjugates_generate xs hx]
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hxb)
  have hm := maximal (conjugates xs) proper (fun A => A ≠ ⊤) proper_iff
    (fun _ _ he hn ht => hn (top_unique (ht.ge.trans he))) hg B hp hb xs [] h
  exact le_antisymm (fun x he => hm x (hx x) he) h

variable [Nontrivial G]

omit hx in
theorem kernel_proper : kernel xs ≠ ⊤ := by
  apply sound _ _ (fun A => A ≠ ⊤) proper_iff
  simp [listGroup]

theorem simple :
    let _ := normal xs hx
    IsSimpleGroup (G ⧸ kernel xs) := by
  let _ := normal xs hx
  let p := QuotientGroup.mk' (kernel xs)
  have : Nontrivial (G ⧸ kernel xs) := QuotientGroup.nontrivial_iff.mpr (kernel_proper xs)
  constructor
  intro B hn
  have hp : Function.Injective (Subgroup.comap p) :=
    Subgroup.comap_injective (QuotientGroup.mk'_surjective _)
  by_cases ht : B.comap p = ⊤
  · exact Or.inr (hp (ht.trans (Subgroup.comap_top p).symm))
  have h : (kernel xs) ≤ B.comap p :=
    (QuotientGroup.ker_mk' _).ge.trans (p.ker_le_comap B)
  exact Or.inl (hp ((maximal_normal xs hx _ ht h).trans (QuotientGroup.ker_mk' _).symm))

end Scan
end GI.Position.Batches.Selection
