module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Masks

@[expose] public section

/-!
# Preserving the exact order of the target halves

The merge reuses the representative of the first successful branch.
Filtering the full ordered roster is therefore justified at the list
level, before assembling any cosets.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.LabelScheme GI.Position.Equalizer

namespace Mask

theorem restrict {X : Type} [DecidableEq X] (xs : List X) (I : Finset X) (m : ℕ) :
    (GI.Tables.Subset.choices xs m).filter (fun J => decide (J ⊆ I)) =
      GI.Tables.Subset.choices (xs.filter (fun x => decide (x ∈ I))) m := by
  induction xs generalizing m with
  | nil => simp [GI.Tables.Subset.choices]
  | cons x xs ih =>
    cases m with
    | zero =>
      cases (x :: xs).filter (fun x => decide (x ∈ I)) <;> simp [GI.Tables.Subset.choices]
    | succ m =>
      rw [GI.Tables.Subset.choices,List.filter_append,List.filter_map,List.filter_cons,
        ih (m+1)]
      by_cases hx : x ∈ I
      · simp [hx,GI.Tables.Subset.choices,Function.comp_def,Finset.insert_subset_iff,ih]
      simp [hx,Function.comp_def,Finset.insert_subset_iff]

variable {α β : Type} {Γ : Context α} {Δ : Context β} {A : α → Board}
    {I J : ∀ i, Finset (A i).X} {l : ∀ i, List (Finset (A i).X)}

variable {m : α → ℕ} (v : Shown Γ A I)

include v

theorem part (u : Num Γ (fun i => 2^(A i).n)) (hm : Num Γ m) :
    Roster Γ A (fun i => GI.Tables.Subset.choices ((A i).d.inside (I i)) (m i)) := by
  let xs := fun i => GI.Tables.Subset.choices (A i).d.points (m i)
  let n := fun i => (xs i).length
  have source : Roster Γ A xs := Mixed.Cover.choices (A := A) (Shown.size v) u hm
  have hx : Shown (Γ.bindFin n) (A ∘ Sigma.fst) (fun z => (xs z.1).get z.2) :=
    Archive.Visible.entries source
  have hi : Shown (Γ.bindFin n) (A ∘ Sigma.fst) (fun z => I z.1) := v.liftFin n
  refine Archive.Visible.congr (Archive.Visible.filter source (fun i J => decide (J ⊆ I i)) ?_)
    (fun i => restrict _ _ _)
  apply (Shown.equal (Shown.union hx hi) hi).congr
  intro z
  rw [decide_eq_true_eq,Finset.union_eq_right]

theorem targets (u : Num Γ (fun i => 2^(A i).n)) (hm : Num Γ m) :
    Roster Γ A (fun i => (A i).d.targets (I i) (m i)) := by
  let xs := fun i => GI.Tables.Subset.choices ((A i).d.inside (I i)) (m i)
  let n := fun i => (xs i).length
  have source := part v u hm
  have hx : Shown (Γ.bindFin n) (A ∘ Sigma.fst) (fun z => (xs z.1).get z.2) :=
    Archive.Visible.entries source
  apply Archive.Visible.filter source (fun i J => decide (J.card = m i))
  apply (bit_eq_num (Shown.card hx) (hm.liftFin n)).congr
  exact fun _ => congrArg bit decide_eq_true_eq.symm

end Mask

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
