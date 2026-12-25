module

public import GITheory.Group.Sift.Chain

@[expose] public section

/-!
# Progress of an incomplete stabilizer chain

At each level keep only the current letters fixing all previous points.
The subgroup they generate can be smaller than the intended stabilizer.
Sifting either verifies membership or supplies a new letter that strictly
increases the sum of orbit lengths, without leaving the ambient group.
-/

namespace GI.Sift

variable {G X : Type*} [Group G] {ρ : RightAction G X} {xs : List X} {x : X}
  {K L : Subgroup G} {s t : List G} {g r : G}

theorem IsBase.mono (hb : IsBase ρ xs K) (h : L ≤ K) : IsBase ρ xs L :=
  fun a ha => hb a (h ha)

theorem IsBase.tail (hb : IsBase ρ (x :: xs) K) : IsBase ρ xs (K ⊓ ρ.stabilizer x) :=
  fun a ha h => hb a ha.1 (List.forall_mem_cons.mpr ⟨ha.2, h⟩)

variable (ρ) [DecidableEq X]

/-- Filter the current list, without adjoining any Schreier generators. -/
def fixing (x : X) (s : List G) : List G := s.filter fun g => decide (ρ.act x g = x)

theorem fixing_length (x : X) (s : List G) : (fixing ρ x s).length ≤ s.length :=
  List.length_filter_le _ _

theorem fixing_le (x : X) (s : List G) :
    listGroup (fixing ρ x s) ≤ listGroup s ⊓ ρ.stabilizer x := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  obtain ⟨h, he⟩ := List.mem_filter.mp (show g ∈ fixing ρ x s from hg)
  have hg := of_decide_eq_true he
  exact ⟨Subgroup.subset_closure h, hg⟩

theorem fixing_cons (x : X) (s : List G) (h : ρ.act x r = x) :
    fixing ρ x (r :: s) = r :: fixing ρ x s :=
  List.filter_cons_of_pos (decide_eq_true h)

variable [Fintype X]

/-- The tentative chain obtained from one generating list. -/
def tentative : List X → List G → Chain G X
  | [], _ => []
  | x :: xs, s => (x, orbitReps ρ x s) :: tentative xs (fixing ρ x s)

/-- Number of stored representatives, counted separately at each level. -/
def mass (xs : List X) (s : List G) : ℕ :=
  ((tentative ρ xs s).map fun p => p.2.length).sum

@[simp] theorem mass_nil (s : List G) : mass ρ [] s = 0 := rfl

theorem mass_cons (x : X) (xs : List X) (s : List G) :
    mass ρ (x :: xs) s = (orbitReps ρ x s).length + mass ρ xs (fixing ρ x s) := rfl

theorem mass_le (xs : List X) (s : List G) : mass ρ xs s ≤ xs.length * Fintype.card X := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [mass_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih _) (orbitReps_length _ _ _)

theorem reached_subset (x : X) (h : s ⊆ t) :
    reached ρ x s (Fintype.card X) ⊆ reached ρ x t (Fintype.card X) := by
  intro y hy
  obtain ⟨r, hr, rfl⟩ := (mem_reached _ _ _).mp hy
  have hle : listGroup s ≤ listGroup t := Subgroup.closure_mono (fun _ hx => h hx)
  exact (mem_reached _ _ _).mpr
    (orbitReps_complete ρ x t (hle (orbitReps_inside ρ x s _ hr)))

theorem orbitReps_mono (x : X) (h : s ⊆ t) :
    (orbitReps ρ x s).length ≤ (orbitReps ρ x t).length := by
  simpa only [reached_card, orbitReps] using Finset.card_le_card (reached_subset ρ x h)

theorem mass_mono (xs : List X) (h : s ⊆ t) : mass ρ xs s ≤ mass ρ xs t := by
  induction xs generalizing s t with
  | nil => simp
  | cons x xs ih =>
    rw [mass_cons, mass_cons]
    exact Nat.add_le_add (orbitReps_mono ρ x h) (ih (List.filter_subset _ h))

theorem mass_grows_here (x : X) (xs : List X) (s : List G) (g : G)
    (hm : ρ.act x (representative ρ x (orbitReps ρ x s) g) ≠ ρ.act x g) :
    mass ρ (x :: xs) s < mass ρ (x :: xs) (g :: s) := by
  have hsub : s ⊆ g :: s := List.subset_cons_of_subset g (fun _ h => h)
  have hlt : reached ρ x s (Fintype.card X) ⊂ reached ρ x (g :: s) (Fintype.card X) := by
    refine ⟨reached_subset ρ x hsub, ?_⟩
    intro h
    have hg : g ∈ listGroup (g :: s) := Subgroup.subset_closure List.mem_cons_self
    have hi := (mem_reached ρ x (g :: s) (n := Fintype.card X)).mpr
      (orbitReps_complete _ _ _ hg)
    exact hm (representative_image _ _ ((mem_reached _ _ _).mp (h hi)))
  rw [mass_cons, mass_cons]
  apply Nat.add_lt_add_of_lt_of_le _ (mass_mono ρ xs (List.filter_subset _ hsub))
  simpa only [reached_card, orbitReps] using Finset.card_lt_card hlt

theorem mass_grows_below (x : X) (xs : List X) (s : List G) (r : G)
    (hr : ρ.act x r = x) (hlt : mass ρ xs (fixing ρ x s) < mass ρ xs (r :: fixing ρ x s)) :
    mass ρ (x :: xs) s < mass ρ (x :: xs) (r :: s) := by
  rw [mass_cons, mass_cons, fixing_cons ρ x s hr]
  exact Nat.add_lt_add_of_le_of_lt
    (orbitReps_mono ρ _ (List.subset_cons_of_subset _ (fun _ h => h))) hlt

/-- Return the first residual that moves its base point outside the
currently represented orbit. Success for an incomplete chain is already
a certificate of membership. -/
def missing : List X → List G → G → Option G
  | [], _, _ => none
  | x :: xs, s, g =>
    let R := orbitReps ρ x s
    if ρ.act x (representative ρ x R g) = ρ.act x g then
      missing xs (fixing ρ x s) (residual ρ x R g)
    else some g

/-- The ambient subgroup contains the candidate and all current letters.
The base need only separate elements of that ambient subgroup. -/
theorem missing_spec (hb : IsBase ρ xs K) (hs : listGroup s ≤ K) (hg : g ∈ K) :
    match missing ρ xs s g with
    | none => g ∈ listGroup s
    | some r => r ∈ K ∧ mass ρ xs s < mass ρ xs (r :: s) := by
  induction xs generalizing K g s with
  | nil =>
    rw [missing, hb g hg (by simp)]
    exact (listGroup s).one_mem
  | cons x xs ih =>
    rw [missing]
    by_cases he : ρ.act x (representative ρ x (orbitReps ρ x s) g) = ρ.act x g
    · rw [ite_eq_left he]
      have hrep := representative_inside ρ x s g
      have hres : residual ρ x (orbitReps ρ x s) g ∈ K ⊓ ρ.stabilizer x := by
        refine ⟨K.mul_mem hg (K.inv_mem (hs hrep)), ?_⟩
        change ρ.act x (g * (representative ρ x (orbitReps ρ x s) g)⁻¹) = x
        rw [ρ.act_mul]
        exact (ρ.act_eq_iff _ _ _).mp he
      have hle := (fixing_le ρ x s).trans (inf_le_inf hs (le_refl (ρ.stabilizer x)))
      have h := ih hb.tail hle hres
      cases hmiss : missing ρ xs (fixing ρ x s) (residual ρ x (orbitReps ρ x s) g) with
      | none =>
        rw [hmiss] at h
        have hr := ((fixing_le ρ x s) h).1
        simpa [residual] using (listGroup s).mul_mem hr hrep
      | some r =>
        rw [hmiss] at h
        exact ⟨h.1.1, mass_grows_below ρ x xs s r h.1.2 h.2⟩
    · rw [ite_eq_right he]
      exact ⟨hg, mass_grows_here ρ x xs s g he⟩

end GI.Sift
