module

public import GIReduce.Bound.Height.Step
public import GITheory.Group.Height.Endpoints

@[expose] public section

/-!
# Recording the generator lists of the residual filtration

Each stored entry is the full preimage in the original faithful
permutation group. The recursion computes a new entry once and
retains the previous entries for the delayed action tests.
-/

namespace GI.Height.Compute

open Service Function Subgroup Vector.Affine.Search

variable {G H X : Type} [Group G] [Group H] [Finite H]

structure Track (π : G →* H) (n j : ℕ) where
  entry : ℕ → Node G n
  valid : ∀ i ≤ j, (entry i).group = (residual i H).comap π

namespace Track

variable [Fintype X] [DecidableEq X] [DecidableEq G] {π : G →* H} {j : ℕ}
    (a : Pricer) (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (hπ : Surjective π) (K : Node G (Fintype.card X)) (hK : K.group = π.ker)

def start (π : G →* H) : Track π (Fintype.card X) 0 where
  entry := fun _ => ⟨⊤,inferInstance,D.reduce s,(D.reduce_eq s).trans hs,D.reduce_bound _⟩
  valid := by
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi,residual.zero,Subgroup.comap_top]

variable (r : Track π (Fintype.card X) j)

omit [DecidableEq X] [DecidableEq G] in
section

abbrev F := (r.entry j).group

def roots := fullList r.F (r.entry j).gens (r.entry j).generated

theorem roots_eq : listGroup r.roots = ⊤ := fullList_eq _ _ _

theorem roots_length : r.roots.length ≤ Fintype.card X ^ 2 := by
  rw [roots,fullList,liftList_length]
  exact (r.entry j).short

include hK in
theorem above : K.group ≤ r.F :=
  hK.le.trans ((π.ker_le_comap _).trans (r.valid j le_rfl).ge)

def low : Node r.F (Fintype.card X) where
  group := (π.subgroupMap r.F).ker
  normal := inferInstance
  gens := (fullList K.group K.gens K.generated).map (inclusion (r.above K hK))
  generated := by
    rw [listGroup_map,fullList_eq,Subgroup.map_top,inclusion_range,ker_subgroupMap,← hK]
  short := by
    rw [List.length_map,fullList,liftList_length]
    exact K.short

def lists (i : ℕ) := (r.entry i).gens

theorem lists_eq (i : ℕ) (hi : i ≤ j) : listGroup (r.lists i) = (residual i H).comap π :=
  (r.entry i).generated.trans (r.valid i hi)

end

def next := step a (D.restrict r.F) r.roots r.roots_eq (r.low K hK) r.lists j

include hπ in
theorem next_iff (z : r.F) :
    z ∈ listGroup (r.next a D K hK) ↔ z.val ∈ (residual (j+1) H).comap π := by
  have := Finite.of_injective _ D.faithful
  exact step_iff _ _ _ _ _ _ _ π hπ rfl r.lists_eq (r.valid j le_rfl) z

def update : Node G (Fintype.card X) where
  group := (residual (j+1) H).comap π
  normal := inferInstance
  gens := (r.next a D K hK).map r.F.subtype
  generated := by
    rw [listGroup_map]
    apply le_antisymm
    · exact map_le_iff_le_comap.mpr (fun z hz => (r.next_iff a D hπ K hK z).mp hz)
    intro g hg
    have hl : (residual (j+1) H).comap π ≤ r.F :=
      (comap_mono (residual.antitone H (Nat.le_succ j))).trans (r.valid j le_rfl).ge
    exact ⟨⟨g,hl hg⟩,(r.next_iff a D hπ K hK _).mpr hg,rfl⟩
  short := by
    rw [List.length_map]
    exact step_short _ _ _ _ _ _ _

def advance : Track π (Fintype.card X) (j+1) :=
  let u := r.update a D hπ K hK
  { entry := fun i => if i = j+1 then u else r.entry i
    valid := by
      intro i hi
      split
      · subst i
        rfl
      exact r.valid i (by omega) }

def build : (k : ℕ) → Track π (Fintype.card X) k
  | 0 => start D s hs π
  | k+1 => (build k).advance a D hπ K hK

end Track
end GI.Height.Compute

