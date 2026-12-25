module

public import GIReduce.Algebra.Finite.Selection.Commuting

@[expose] public section

/-!
# Testing transitivity on primitive labels

If the first orbit is proper, the sum of its ranges is a proper stable
subspace. Row reduction keeps the cut small even when many labels are
combined.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Module Solvable

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] (N : Frame p P)
    {B : Subalgebra (ZMod p) (End (ZMod p) N.V)}

def partSum (s : List (Label B)) := echelon (s.flatMap N.partRows) N.coords.tests

theorem partSum_length (s : List (Label B)) :
    (N.partSum s).length ≤ N.coords.tests.length := echelon_length _ _

theorem partSum_span (s : List (Label B)) {R : Label B → Prop} (hr : ∀ i, i ∈ s ↔ R i) :
    rowSpan (ZMod p) (N.partSum s) = ⨆ i : {i // R i}, part i.val := by
  rw [partSum,(echelon_correct _ _ (fun x _ => N.coords.separates x)).1]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    apply le_iSup (fun i : {i // R i} => part i.val) ⟨b,(hr b).mp hb⟩
    exact (N.part_exact b).le (row_mem hx)
  · apply iSup_le
    intro i
    rw [← N.part_exact]
    exact Submodule.span_mono fun x hx => List.mem_flatMap.mpr
      ⟨i.val,(hr _).mpr i.property,hx⟩

variable [Fintype (Label B)] [DecidableEq (Label B)] (h : N.action.Normalizes B)
    (b : Label B)

def orbitList : List (Label B) :=
  let ρ := N.action.onLabels h
  (Sift.orbitReps ρ b N.gens).map (ρ.act b)

theorem orbit_iff (c : Label B) :
    c ∈ N.orbitList h b ↔ ∃ g, (N.action.onLabels h).act b g = c := by
  rw [orbitList,List.mem_map]
  refine ⟨fun ⟨g,_,he⟩ => ⟨g,he⟩,?_⟩
  rintro ⟨g,rfl⟩
  exact Sift.orbitReps_complete _ _ _ (N.generated.symm ▸ Subgroup.mem_top g)

def transitiveTest (xs : List (Label B)) : Bool :=
  let ys := N.orbitList h b
  xs.all fun c => decide (c ∈ ys)

theorem transitiveTest_iff (xs : List (Label B)) (hx : ∀ c, c ∈ xs) :
    N.transitiveTest h b xs ↔ (N.action.onLabels h).Transitive := by
  simp only [transitiveTest,List.all_eq_true,decide_eq_true_eq,orbit_iff]
  constructor
  · intro ht i j
    obtain ⟨g,rfl⟩ := ht i (hx i)
    obtain ⟨k,rfl⟩ := ht j (hx j)
    exact ⟨g⁻¹*k,by rw [RightAction.act_mul,RightAction.act_inv]⟩
  · exact fun ht i _ => ht b i

def orbitCut (ht : ¬ (N.action.onLabels h).Transitive) : N.Cut where
  rows := N.partSum (N.orbitList h b)
  stable := by
    rw [partSum_span _ _ (N.orbit_iff h b)]
    intro g
    apply Submodule.eq_of_le_of_finrank_le _ (N.action.map_dimension _ g).symm.le
    rw [Submodule.map_iSup]
    apply iSup_le
    rintro ⟨_,k,rfl⟩
    rw [part,← N.action.subspaces_act,N.action.move_range h,← RightAction.act_mul]
    exact le_iSup_of_le ⟨_,k*g,rfl⟩ le_rfl
  nonzero := by
    rw [partSum_span _ _ (N.orbit_iff h b)]
    intro he
    apply part_nonzero b
    apply bot_unique
    exact (le_iSup (fun i : {i // ∃ g, (N.action.onLabels h).act b g = i} => part i.val)
      ⟨b,1,RightAction.act_one _ _⟩).trans he.le
  proper := by
    have hx : ∃ i, ¬ ∃ g, (N.action.onLabels h).act b g = i := by
      by_contra! ha
      apply ht
      intro i j
      obtain ⟨g,rfl⟩ := ha i
      obtain ⟨k,rfl⟩ := ha j
      exact ⟨g⁻¹*k,by rw [RightAction.act_mul,RightAction.act_inv]⟩
    obtain ⟨i,hi⟩ := hx
    rw [partSum_span _ _ (N.orbit_iff h b)]
    intro he
    have hk : ⊤ ≤ i.val.val.ker := by
      rw [← he]
      exact iSup_le fun c => part_killed (fun hc => hi (hc.symm ▸ c.property))
    exact i.property.2.2.1 (Subtype.ext (LinearMap.ker_eq_top.mp (top_unique hk)))

end GI.FiniteAlgebra.Dispatch.Frame
