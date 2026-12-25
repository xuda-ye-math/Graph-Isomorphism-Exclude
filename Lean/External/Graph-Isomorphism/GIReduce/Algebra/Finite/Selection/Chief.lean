module

public import GIReduce.Algebra.Finite.Selection.Roster

@[expose] public section

/-!
# Selecting a chief section by generator containment

A candidate is accepted if it strictly extends the scalar group and
no smaller nontrivial candidate lies inside it. Every intermediate
normal subgroup would itself have a nontrivial candidate. Thus this
finite list test certifies the chief property in the full group.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Solvable

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    (N : Frame p P) (a d : List N.G)

def leastTest (xs : List (List N.G)) (t : List N.G) : Bool :=
  !N.contains a t && xs.all fun u =>
    N.contains a u || !N.contains t u || N.contains u t

theorem leastTest_iff (xs : List (List N.G)) (t : List N.G) :
    N.leastTest a xs t ↔ ¬ listGroup t ≤ listGroup a ∧
      ∀ u ∈ xs, ¬ listGroup u ≤ listGroup a → listGroup u ≤ listGroup t → listGroup t ≤ listGroup u := by
  have hf (s t : List N.G) : N.contains s t = false ↔ ¬ listGroup t ≤ listGroup s := by
    rw [← N.contains_iff]
    exact (Bool.not_eq_true _).to_iff.symm
  simp only [leastTest,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    hf,List.all_eq_true,N.contains_iff]
  grind

def chiefRows : List N.G :=
  let xs := N.trials a d
  (xs.find? (N.leastTest a xs)).getD []

variable [(listGroup a).Normal] [(listGroup d).Normal]
    (hi : (listGroup a).relIndex (listGroup d) ≤ N.dimension^2)
    (ha : listGroup a < listGroup d)
include hi ha

theorem chief_exists :
    ∃ t ∈ N.trials a d, N.leastTest a (N.trials a d) t := by
  obtain ⟨B,hB,hb,hs⟩ := choose_section ha
  obtain ⟨t,ht,ht',hle⟩ := N.trials_refine a d hi B hs.strict hb
  obtain ⟨hn,ha',_⟩ := N.trial_spec a d ha.le t ht
  have he := (hs.gap _ hn ha' hle).resolve_left (fun h => ht' h.le)
  refine ⟨t,ht,(N.leastTest_iff a _ t).mpr ⟨ht',?_⟩⟩
  intro u hu hu' h
  obtain ⟨hn',ha'',_⟩ := N.trial_spec a d ha.le u hu
  rw [he] at h ⊢
  exact ((hs.gap _ hn' ha'' h).resolve_left (fun e => hu' e.le)).ge

theorem chief_pick :
    N.chiefRows a d ∈ N.trials a d ∧ N.leastTest a (N.trials a d) (N.chiefRows a d) := by
  simp only [chiefRows]
  cases e : (N.trials a d).find? (N.leastTest a (N.trials a d)) with
  | none =>
    obtain ⟨t,ht,he⟩ := N.chief_exists a d hi ha
    exact False.elim (List.find?_eq_none.mp e t ht he)
  | some t => exact ⟨List.mem_of_find?_eq_some e,List.find?_some e⟩

theorem chief_spec :
    let U := listGroup (N.chiefRows a d)
    ∃ _ : U.Normal, U ≤ listGroup d ∧ ChiefStep (listGroup a) U := by
  obtain ⟨ht,he⟩ := N.chief_pick a d hi ha
  obtain ⟨hn,h₁,h₂⟩ := N.trial_spec a d ha.le _ ht
  obtain ⟨h₃,h₄⟩ := (N.leastTest_iff a _ _).mp he
  refine ⟨hn,h₂,lt_of_le_not_ge h₁ h₃,?_⟩
  intro B hB hb h
  rcases hb.eq_or_lt with he | hlt
  · exact Or.inl he.symm
  obtain ⟨u,hu,hu',hle⟩ := N.trials_refine a d hi B hlt (h.trans h₂)
  exact Or.inr (le_antisymm h ((h₄ u hu hu' (hle.trans h)).trans hle))

theorem chief_length : (N.chiefRows a d).length ≤ Nat.card P * Nat.card P :=
  (N.trials_length a d hi).2 _ (N.chief_pick a d hi ha).1

end GI.FiniteAlgebra.Dispatch.Frame
