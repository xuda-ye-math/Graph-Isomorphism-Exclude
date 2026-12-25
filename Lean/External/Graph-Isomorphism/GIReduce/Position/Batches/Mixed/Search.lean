module

public import GIReduce.Position.Batches.Mixed.Seeds
public import GITheory.Position.Batches.Mixed.Pick.Seed
public import GITheory.Position.Budget.Price

@[expose] public section

/-!
# Finding a local seed by a bounded scan

The search does not compute simple factors. It tests candidate subsets
in the supplied order and expands the generator orbit for at most a
fixed number of rounds. Strict growth certifies that any orbit passing
the length test is already complete.
-/

namespace GI.Position.Batches.Mixed.Node

open Tables GI.Selection Pick

universe u
variable {G P : Type} {ι F : Type*} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
  (N : Node.{u} G ι P F t)

def candidates := Subset.choices N.R.positions (t^2)

theorem candidate_iff (B : Finset N.X) : B ∈ N.candidates ↔ B.card ≤ t^2 :=
  Subset.mem_choices _ N.R.complete

theorem candidates_count (hd : N.degree ≤ 2^t) :
    N.candidates.length ≤ 2^((t+1)*t^2) := by
  refine (Subset.choices_length _ _).trans ?_
  rw [N.position_length,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.add_le_add_right hd 1).trans (by
    rw [pow_succ]
    have : 0 < (2:ℕ)^t := Nat.pow_pos (by decide)
    omega)) _

abbrev seedAction := (subsets N.A.action).comap N.η

def budget := min (2^(8*t^2)) N.candidates.length

def trial (B : Finset N.X) := Sift.stages N.seedAction B N.R.actual N.budget

theorem trial_count {B : Finset N.X} (hb : B.card ≤ t^2) (j : ℕ) :
    (Sift.stages N.seedAction B N.R.actual j).length ≤ N.candidates.length := by
  rw [← Sift.reached_card]
  refine (Finset.card_le_card (t := N.candidates.toFinset) ?_).trans (List.toFinset_card_le _)
  intro U hu
  obtain ⟨g,_,rfl⟩ := (Sift.mem_reached _ _ _).mp hu
  exact List.mem_toFinset.mpr ((N.candidate_iff _).mpr ((N.act_card _ _).le.trans hb))

theorem trial_volume (B : Finset N.X) :
    (N.trial B).length ≤ volume N.seedAction ⊤ B := by
  rw [trial,← Sift.reached_card]
  let s := Sift.reached N.seedAction B N.R.actual N.budget
  have hs : (s : Set (Finset N.X)) ⊆ images N.seedAction ⊤ B := by
    intro U hu
    obtain ⟨g,_,rfl⟩ := (Sift.mem_reached _ _ _).mp hu
    exact ⟨⟨g,Subgroup.mem_top _⟩,rfl⟩
  have hi := Nat.card_le_card_of_injective _ (Set.inclusion_injective hs)
  change Nat.card s ≤ _ at hi
  rwa [Nat.card_eq_fintype_card (α := ↥s),Fintype.card_coe] at hi

def passes (B : Finset N.X) : Bool :=
  decide (B.card = min N.degree (t^2)) && decide ((N.trial B).length ≤ N.budget)

theorem passes_iff (B : Finset N.X) :
    N.passes B ↔ B.card = min N.degree (t^2) ∧ (N.trial B).length ≤ N.budget := by
  simp [passes]

def search := N.candidates.find? N.passes

theorem found (hg : SimpleBound t (N.A.outer N.η).range) (hd : N.degree ≤ 2^t) :
    ∃ B, N.search = some B := by
  let R := WreathAction.action (N.A.action.comp N.η)
  obtain ⟨B,hc,hv⟩ := local_seed R hg ((Nat.card_eq_fintype_card (α := N.X)).le.trans hd)
  have hm := hc.le.trans (min_le_right _ _)
  have h : N.search.isSome := by
    apply List.find?_isSome.mpr
    refine ⟨B,(N.candidate_iff _).mpr hm,(N.passes_iff _).mpr ⟨hc,?_⟩⟩
    exact le_min ((N.trial_volume B).trans hv) (N.trial_count hm _)
  exact Option.isSome_iff_exists.mp h

variable (B : Finset N.X) (h : N.passes B)

include h in
theorem trial_exact (U : Finset N.X) :
    U ∈ (N.trial B).map (N.seedAction.act B) ↔ ∃ g, N.seedAction.act B g = U := by
  rw [List.mem_map]
  constructor
  · exact fun ⟨g,_,hg⟩ => ⟨g,hg⟩
  rintro ⟨g,rfl⟩
  apply (Sift.mem_reached _ _ _).mp
  by_contra hmiss
  have hh := Sift.strict_growth N.seedAction B N.R.actual
    (N.R.actual_top.symm ▸ Subgroup.mem_top g) N.budget hmiss
  rw [Sift.reached_card] at hh
  exact hh.not_ge ((N.passes_iff B).mp h).2

def accepted : N.Rows where
  points := (N.trial B).map (N.seedAction.act B)
  distinct := Sift.stages_nodup _ _ _ _
  closed U hU g := by
    obtain ⟨u,rfl⟩ := (N.trial_exact B h _).mp hU
    exact (N.trial_exact B h _).mpr ⟨u*g,N.seedAction.act_mul _ _ _⟩

theorem accepted_center : B ∈ (N.accepted B h).points :=
  (N.trial_exact B h B).mpr ⟨1,N.seedAction.act_one _⟩

theorem accepted_count : (N.accepted B h).points.length ≤ 2^(8*t^2) := by
  rw [accepted,List.length_map]
  exact ((N.passes_iff B).mp h).2.trans (min_le_left _ _)

theorem accepted_card (U : Finset N.X) (hu : U ∈ (N.accepted B h).points) :
    U.card = min N.degree (t^2) := by
  obtain ⟨g,rfl⟩ := (N.trial_exact B h U).mp hu
  exact (N.act_card _ _).trans ((N.passes_iff B).mp h).1

end GI.Position.Batches.Mixed.Node
