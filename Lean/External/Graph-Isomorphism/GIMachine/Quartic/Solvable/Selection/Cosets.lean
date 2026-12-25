module

public import GIMachine.Quartic.Solvable.Selection.Lists

@[expose] public section

/-!
# Ordered subgroup and quotient generators by membership

The bounded orbit search used by the semantic selection algorithm stops
at saturation. At a valid index bound its list equals the final list
of the formula loop, including the order of the representatives.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open GI.Sift GI.Position.Batches GI.Tables.Bounded
open GI.Faithful (Perm)
open GI.RAM.First.Affine.Chart

private theorem complete {J X : Type} [Group J] [DecidableEq X]
    (ρ : RightAction J X) (x : X) (s : List J) (b : ℕ)
    (h : ∀ j, (stages ρ x s j).length ≤ b) :
    representatives ρ x s b = some (stages ρ x s b) := by
  obtain ⟨l,hl⟩ := representatives_complete h
  obtain ⟨_,i,rfl,ht⟩ := search_success (n := 0) hl (h 0)
  rw [hl]
  congr 1
  rcases le_total i b with hi|hi
  · exact Image.stable _ _ _ ht hi
  have hb := h b
  have hu : (stages ρ x s (b+1)).length ≤ (stages ρ x s b).length := by
    rw [← reached_card] at hb
    rw [← reached_card,← reached_card]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨g,hg,rfl⟩ := (mem_reached ρ x s).mp hy
    by_contra miss
    exact hb.not_gt (strict_growth ρ x s (stages_inside _ _ _ _ _ hg) b miss)
  exact (Image.stable _ _ _ hu hi).symm

private theorem coset_bound {J : Type} [Group J] [Finite J]
    (K : Subgroup J) [DecidableEq (J ⧸ K)] (s : List J) (b : ℕ) (hi : K.index ≤ b)
    (j : ℕ) : (stages (cosets K) (QuotientGroup.mk 1) s j).length ≤ b := by
  let := Fintype.ofFinite (J ⧸ K)
  rw [← reached_card]
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at hi
  exact (Finset.card_le_univ _).trans hi

variable {J : α → Type} [∀ i, Group (J i)] [∀ i, Finite (J i)]
    {n b : α → ℕ} (K : ∀ i, Subgroup (J i))
    (f : ∀ i, J i →* Perm (n i)) (s : ∀ i, List (J i))
    (check : ∀ i, J i → Bool) (ok : ∀ i g, check i g = true ↔ g ∈ K i)
    (hn : Num Γ n) (hb : Num Γ b) (hs : PermList Γ (fun i => (s i).map (f i)))
    (hi : ∀ i, (K i).index ≤ b i)
    (hm : Seed.Matches Γ (fun i => cosets (K i)) (fun _ => QuotientGroup.mk 1) f)

include hn hb hs hi hm

theorem tails_word :
    PermList Γ (fun i => (tails (K i) (check i) (ok i) (s i) (b i)).map (f i)) := by
  let : ∀ i, DecidableEq (J i ⧸ K i) := fun i => cosetEq (K i) (check i) (ok i)
  have h := Seed.stages (fun i => cosets (K i)) (fun _ => QuotientGroup.mk 1) f s hn hb hs
    (fun i => coset_bound _ _ _ (hi i) _) hm
  apply Word.congr h
  intro i
  simp only [tails,complete _ _ _ _ (coset_bound (K i) (s i) (b i) (hi i)),Option.getD_some]

theorem small_word :
    PermList Γ (fun i => (smallGenerators (K i) (check i) (ok i) (s i) (b i)).map (f i)) := by
  let : ∀ i, DecidableEq (J i ⧸ K i) := fun i => cosetEq (K i) (check i) (ok i)
  have t := tails_word K f s check ok hn hb hs hi hm
  exact LabelScheme.Schreier.list (ρ := fun i => cosets (K i))
    (x := fun _ => QuotientGroup.mk 1) (f := f) hm hn
    (fun i => tails (K i) (check i) (ok i) (s i) (b i)) t s hs

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
