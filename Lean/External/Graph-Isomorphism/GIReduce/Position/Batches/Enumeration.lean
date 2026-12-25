module

public import GIReduce.Position.Batches.SubgroupScan
public import GITheory.Table.Branches

@[expose] public section

/-!
# Splitting one row transporter into cosets of a smaller subgroup

Use a row orbit search to choose one transporter. Its setwise
stabilizer is then split by a bounded-index membership predicate.
A failed orbit search returns the empty list. All bounds use the
number of numbered rows, independent of the full subset domain.
-/

namespace GI.Position.Batches

variable {S P : Type*} [Group S] [Fintype P] [DecidableEq P] (s : List S)
  (ρ : RightAction S P) (i j : P) (K : Subgroup (ρ.stabilizer i))
  (check : ρ.stabilizer i → Bool) (ok : ∀ g, check g ↔ g ∈ K) (cap : ℕ)

def anchorRow : Option S :=
  (Sift.orbitReps ρ i s).find? (fun g => decide (ρ.act i g = j))

theorem anchorRow_spec (hs : listGroup s = ⊤) (g : S) (hg : ρ.act i g = j) :
    ∃ z, anchorRow s ρ i j = some z ∧ ρ.act i z = j := by
  cases h : anchorRow s ρ i j with
  | none =>
    obtain ⟨z,hz,he⟩ := Sift.orbitReps_complete ρ i s (show g ∈ listGroup s by rw [hs]; trivial)
    exact False.elim ((List.find?_eq_none.mp h z hz) (decide_eq_true (he.trans hg)))
  | some z => exact ⟨z,rfl,of_decide_eq_true (List.find?_some (p := fun g => decide (ρ.act i g = j)) h)⟩

def branchCosets : List (GeneratorCoset S) :=
  match anchorRow s ρ i j with
  | none => []
  | some z =>
    let us := stabRows s ρ i
    let ks := (smallGenerators K check ok us cap).map (ρ.stabilizer i).subtype
    (tails K check ok us cap).map fun r => ⟨ks,r.val*z⟩

variable [Finite S] (hs : listGroup s = ⊤) (hi : K.index ≤ cap)

include hs hi

theorem branchCosets_count : (branchCosets s ρ i j K check ok cap).length ≤ cap := by
  rw [branchCosets]
  split
  · exact Nat.zero_le _
  · rw [List.length_map]
    exact (tails_spec _ _ _ _ _ (stabRows_generated s ρ i hs) hi).1

theorem branchCosets_spec (q : GeneratorCoset S) (hq : q ∈ branchCosets s ρ i j K check ok cap) :
    ρ.act i q.rep = j ∧ listGroup q.generators = K.map (ρ.stabilizer i).subtype ∧
    q.generators.length ≤ cap * (2 * (Fintype.card P * (2 * s.length))) := by
  rw [branchCosets] at hq
  split at hq
  · contradiction
  next z hz =>
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hq
    have h₁ := smallGenerators_spec K check ok _ cap (stabRows_generated s ρ i hs) hi
    have h₂ : ρ.act i z = j := of_decide_eq_true (List.find?_some (p := fun g => decide (ρ.act i g = j)) hz)
    have h₃ : ρ.act i r.val = i := r.property
    dsimp only
    rw [RightAction.act_mul,h₃,h₂,listGroup_map,h₁.1,List.length_map]
    exact ⟨rfl,rfl,h₁.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (stabRows_length _ _ _)))⟩

theorem branchCosets_cover (g : S) (hg : ρ.act i g = j) :
    ∃ q ∈ branchCosets s ρ i j K check ok cap, g ∈ q.solutions := by
  obtain ⟨z,hz,he⟩ := anchorRow_spec s ρ i j hs g hg
  have h : g*z⁻¹ ∈ ρ.stabilizer i := by
    rw [RightAction.mem_stabilizer,RightAction.act_mul,hg,← he,RightAction.act_inv]
  let u : ρ.stabilizer i := ⟨_,h⟩
  have hgen := stabRows_generated s ρ i hs
  obtain ⟨r,hr,hu⟩ := (tails_spec K check ok _ cap hgen hi).2 u
  rw [branchCosets,hz]
  refine ⟨_,List.mem_map_of_mem hr,?_⟩
  change g*(r.val*z)⁻¹ ∈ listGroup
    ((smallGenerators K check ok (stabRows s ρ i) cap).map (ρ.stabilizer i).subtype)
  rw [listGroup_map,(smallGenerators_spec K check ok _ cap hgen hi).1,mul_inv_rev,← mul_assoc]
  exact Subgroup.mem_map_of_mem _ hu

end GI.Position.Batches
