module

public import Isomorphism.LogSquared.MinimalRAM.Loop

@[expose] public section

/-! # Forcing normality and retaining the original denominator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



open GI.LogSquared.QuotientChief QuotientChief.Dispatch

variable {m : ℕ} (c : Cover (Fin m))

def baseList (i : Index c) := trial c i ++ c.relations

def proposal (i : Index c) :=
  NormalList.compute c.action (List.finRange m) c.generators (baseList c i)

abbrev candidate (i : Index c) := listGroup (proposal c i)

theorem short_list (i : Index c) : (proposal c i).length ≤ m^2 := by
  have h := NormalList.length_le c.action (List.finRange m) c.generators (baseList c i)
    c.action_faithful List.mem_finRange (Fintype.card (Fin m) * Fintype.card (Fin m))
  simpa only [proposal,NormalList.compute,Nat.card_fin,pow_two] using h

theorem closure (i : Index c) :
    candidate c i = Subgroup.normalClosure {x | x ∈ baseList c i} :=
  NormalList.correct _ _ _ _ c.action_faithful List.mem_finRange c.generated

instance candidate_normal (i : Index c) : (candidate c i).Normal := by
  rw [closure]
  infer_instance

theorem lower_bound (i : Index c) : listGroup (trial c i) ⊔ c.denominator ≤ candidate c i := by
  rw [closure,← c.denominator_generated,← listGroup_append,listGroup,Subgroup.closure_le]
  exact Subgroup.subset_normalClosure

theorem saturated (i : Index c) : c.denominator ≤ candidate c i :=
  le_sup_right.trans (lower_bound c i)

theorem restores (i : Index c) (M : Subgroup c.group) [M.Normal]
    (pos : Position c i M) (perfect : Group.IsPerfect (sectionGroup c.denominator M)) :
    candidate c i = M := by
  have h := recovers c i M pos perfect
  apply le_antisymm
  · rw [closure]
    apply Subgroup.normalClosure_le_normal
    rw [← Subgroup.closure_le]
    change listGroup (trial c i ++ c.relations) ≤ M
    rw [listGroup_append,c.denominator_generated,h,sup_eq_left.mpr pos.above]
  · exact h.ge.trans (le_sup_left.trans (lower_bound c i))

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}

theorem proposed (h : Explicit.Wire.Given Γ z) (j : ∀ i, Index (z i))
    (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => (proposal (z i) (j i)).map (z i).group.subtype) := by
  have raw := (trial_word h j hj).append h.relations
  apply Word.congr (h.gens.normal raw h.degree)
  intro i
  apply congrArg (Codec.permutation (n i)).list.put
  have e := Image.normal_map (z i).action (z i).action_faithful (List.finRange (n i))
    List.mem_finRange (z i).group.subtype Subtype.val_injective (Fintype.card_fin _)
    (z i).generators (baseList (z i) (j i))
  rw [baseList,List.map_append] at e
  exact e.symm

end GI.LogSquared.MinimalRAM
end
