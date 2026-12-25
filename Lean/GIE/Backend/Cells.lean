module

public import GIE.Backend.Explicit

@[expose] public section

/-! # Single-cell calls distinguish the denominator from the action kernel -/

namespace GIE.Backend

open GI GI.LogSquared.Explicit

variable {v n t a b : ℕ} {c : Cover (Fin v)} {p : RAM.Program}

def fixed (c : Cover (Fin v)) (n : ℕ) : RightAction c.denote (Fin n) :=
  ⟨fun i _ => i,fun _ => rfl,fun _ _ _ => rfl⟩

def blank (c : Cover (Fin v)) (n : ℕ) : Request c :=
  .table n (fixed c n) (fun _ _ => none)
    ⟨fun _ _ _ h => (Set.notMem_empty _ h).elim,fun _ _ _ _ _ _ _ h => (Set.notMem_empty _ h).elim⟩

theorem no_rows (c : Cover (Fin v)) : (blank c 0).solutions = Set.univ :=
  Set.eq_univ_of_forall fun _ i => Fin.elim0 i

theorem no_entry (c : Cover (Fin v)) : (blank c 1).solutions = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro g h
  exact Set.notMem_empty g (h 0)

def entry (c : Cover (Fin v)) (l : List c.group) : Reply c := some ⟨l,1⟩

theorem entry_exact (l : List c.group) (g : c.denote) :
    g ∈ projected c (entry c l) ↔ g ∈ listGroup (l.map c.project) := by
  change g * (c.project 1)⁻¹ ∈ listGroup (l.map c.project) ↔ _
  rw [map_one,inv_one,mul_one]

def single (c : Cover (Fin v)) (l : List c.group) : Request c :=
  .table 1 (fixed c 1) (fun _ _ => entry c l) (by
    constructor
    · exact fun _ _ _ _ => Subsingleton.elim _ _
    · intro _ _ _ _ g h k hg hh hk
      let K := listGroup (l.map c.project)
      exact (entry_exact _ _).mpr (K.mul_mem (K.mul_mem ((entry_exact _ _).mp hg)
        (K.inv_mem ((entry_exact _ _).mp hh))) ((entry_exact _ _).mp hk)))

theorem single_solution (l : List c.group) (g : c.denote) :
    g ∈ (single c l).solutions ↔ g ∈ listGroup (l.map c.project) :=
  ⟨fun h => (entry_exact l g).mp (h 0),fun h _ => (entry_exact l g).mpr h⟩

theorem group_reply (l : List c.group) {z : Reply c}
    (done : Complete c (single c l).solutions z) :
    ∃ q : GeneratorCoset c.group, z = some q ∧
      listGroup q.generators = listGroup l ⊔ c.denominator ∧ q.generators.length ≤ (v+1)^2 := by
  have hi := (single_solution l 1).mpr (Subgroup.one_mem _)
  cases z with
  | none => exact (Set.notMem_empty _ ((done.empty.mp rfl) ▸ hi)).elim
  | some q =>
    refine ⟨q,rfl,?_,done.success.2.2.2⟩
    have hit := (single_solution l _).mp done.success.1
    rw [← c.denominator_generated, ← listGroup_append, c.lift_list]
    ext g
    rw [done.success.2.1, single_solution, Subgroup.mem_comap]
    constructor
    · intro h
      simpa using (listGroup (l.map c.project)).mul_mem h ((listGroup _).inv_mem hit)
    · exact fun h => (listGroup _).mul_mem h hit

/-- The same bit program is used in all four tests. -/
theorem four_calls (program : Bound p a b) (ht : 5 ≤ t) (hc : GammaHat t c.denote) :
    (∃ q : GeneratorCoset c.group, Call p a b t (single c c.generators) (some q) ∧
       listGroup q.generators = ⊤) ∧
    (∃ q : GeneratorCoset c.group, Call p a b t (single c []) (some q) ∧
       listGroup q.generators = c.denominator) ∧
    Call p a b t (blank c 1) none ∧
    (∃ z, Call p a b t (blank c 0) z ∧ (GeneratorCoset.interpret z).solutions = Set.univ) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨r,h⟩ := request program (single c c.generators) ht hc
    obtain ⟨q,rfl,e,_⟩ := group_reply c.generators h.1
    exact ⟨q,h,by simpa [c.generated] using e⟩
  · obtain ⟨r,h⟩ := request program (single c []) ht hc
    obtain ⟨q,rfl,e,_⟩ := group_reply [] h.1
    have e0 : listGroup ([] : List c.group) = ⊥ := by simp [listGroup]
    exact ⟨q,h,by simpa [e0] using e⟩
  · obtain ⟨r,h⟩ := request program (blank c 1) ht hc
    exact (h.1.empty.mpr (no_entry c)) ▸ h
  · obtain ⟨r,h⟩ := request program (blank c 0) ht hc
    exact ⟨r,h,by rw [h.1.1,no_rows,Set.preimage_univ]⟩

end GIE.Backend
