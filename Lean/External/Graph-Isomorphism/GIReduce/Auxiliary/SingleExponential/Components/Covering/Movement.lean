module

public import GIReduce.Auxiliary.SingleExponential.Components.Movement

@[expose] public section

/-!
# Transport in an arbitrary numbered transitive action

Use the given generator order for the orbit scan. The Schreier
generators and the representative are read from that same scan.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering.Movement

open GI.FiniteAlgebra.Transport

variable {n : ℕ} {G : Type} [Group G] (ρ : RightAction G (Fin n))
    (tr : ∀ i j, ∃ g, ρ.act i g = j) (l : List G) (hl : listGroup l = ⊤)
    (i j : Fin n)

def seek : Option G :=
  (Sift.orbitReps ρ i l).find? fun g => decide (ρ.act i g = j)

include tr hl in
theorem found : (seek ρ l i j).isSome := by
  unfold seek
  cases h : (Sift.orbitReps ρ i l).find? (fun g => decide (ρ.act i g = j)) with
  | some => rfl
  | none =>
    obtain ⟨g,hg⟩ := tr i j
    obtain ⟨a,ha,he⟩ := Sift.orbitReps_complete ρ i l
      (show g ∈ listGroup l from hl.symm ▸ Subgroup.mem_top g)
    exact False.elim (List.find?_eq_none.mp h a ha (decide_eq_true (he.trans hg)))

def representative : G := (seek ρ l i j).get (found ρ tr l hl i j)

theorem seek_eq : seek ρ l i j = some (representative ρ tr l hl i j) :=
  (Option.some_get _).symm

theorem moves : ρ.act i (representative ρ tr l hl i j) = j :=
  of_decide_eq_true (List.find?_some (p := fun g => decide (ρ.act i g = j))
    (seek_eq ρ tr l hl i j))

include hl in
theorem stabilizer :
    listGroup (Sift.stabilizerList ρ i l) = ρ.stabilizer i := by
  rw [Sift.stabilizerList_correct,hl,top_inf_eq]

def gens : List (ρ.stabilizer i) := asMembers (ρ.stabilizer i) _ (stabilizer ρ l hl i)

theorem gens_top : listGroup (gens ρ l hl i) = ⊤ := asMembers_generated _ _ _

theorem gens_map : (gens ρ l hl i).map (ρ.stabilizer i).subtype = Sift.stabilizerList ρ i l := by
  rw [gens,asMembers,List.map_map]
  exact (List.attach_map_val (l := Sift.stabilizerList ρ i l) (f := id)).trans (List.map_id _)

theorem gens_length : (gens ρ l hl i).length ≤ n * (2 * l.length) := by
  rw [← List.length_map (f := (ρ.stabilizer i).subtype),gens_map ρ l hl i]
  simpa only [Fintype.card_fin] using Sift.stabilizerList_length ρ i l

end GI.Auxiliary.SingleExponential.Components.Covering.Movement
