module

public import Isomorphism.LogSquared.FrameRAM.LabelService

@[expose] public section

/-! # Continuing a diagonal test on the remaining displayed labels -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {I S : Type} {T : I → Type} [Group S] [∀ j, Group (T j)]
    [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]
    (s : CoverTable I) (f : ∀ j, S →* T j) (p : Option (GeneratorCoset (S × S)))

def chain : ℕ → Option (GeneratorCoset (S × S))
  | 0 => p
  | k+1 =>
    if h : k < s.rows.length then step (f (s.rows.get ⟨k,h⟩)) (chain k) else none

theorem next (j : Fin s.rows.length) :
    chain s f p (j.val+1) = step (f (s.rows.get j)) (chain s f p j.val) := by
  rw [chain,dite_eq_left j.isLt]

theorem agrees (k : ℕ) (hk : k ≤ s.rows.length) (g : S × S) :
    g ∈ answers (chain s f p k) ↔ g ∈ answers p ∧
      ∀ j : Fin s.rows.length, j.val < k → f (s.rows.get j) g.1 = f (s.rows.get j) g.2 := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    let j : Fin s.rows.length := ⟨k,hk⟩
    rw [next s f p j,exact_step,Set.mem_inter_iff,ih (by omega),SetLike.mem_coe,mem_equalPairs]
    constructor
    · rintro ⟨⟨hg,earlier⟩,last⟩
      refine ⟨hg,?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · exact earlier i h
      · rw [show i = j from Fin.ext h]
        exact last
    rintro ⟨hg,all⟩
    exact ⟨⟨hg,fun i h => all i (by omega)⟩,all j (Nat.lt_succ_self k)⟩

abbrev listed := chain s f p s.rows.length


theorem exact_listed (g : S × S) :
    g ∈ answers (listed s f p) ↔ g ∈ answers p ∧ ∀ j, f j g.1 = f j g.2 := by
  rw [listed,agrees s f p _ le_rfl]
  refine and_congr_right' ⟨?_,fun h j _ => h _⟩
  intro h j
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (s.all j)
  exact h i i.isLt

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
