module

public import Isomorphism.LogSquared.MinimalRAM.Lower

@[expose] public section

/-! # Binary execution of a single descent step -/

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



variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
variable (h : Explicit.Wire.Given Γ z) (j : ∀ i, Fin (length (z i)))
    (hj : Num Γ (fun i => (j i).val)) (l : ∀ i, List (z i).group)
    (hl : PermList Γ (fun i => (l i).map (z i).group.subtype))
include h

include hl in
theorem derived_word : PermList Γ (fun i => (commList (z i) (l i)).map (z i).group.subtype) := by
  apply Word.congr (Atom.Grow.bracket_word h.gens hl h.degree)
  intro i
  exact congrArg (Codec.permutation (n i)).list.put
    (Atom.Grow.bracket_map (Morphism.view (z i)).D (z i).group.subtype Subtype.val_injective
      (Fintype.card_fin _) (z i).generators (l i)).symm

theorem listed (k : α → ℕ) (hk : Num Γ k) :
    PermList Γ (fun i => (gens (z i) (k i)).map (z i).group.subtype) :=
  QuotientChief.visible h _ hk

include hj hl

theorem factors (hn : ∀ i, ¬ Dispatch.comm (z i) (j i)) :
    PermList Γ (fun i => (nonab (z i) (j i) (hn i) (l i)).map (z i).group.subtype) := by
  let p := fun i => Dispatch.product (z i) (j i) (hn i)
  have given : Piece.Given p Γ := ⟨⟨h.degree,h.gens,listed h _ hj⟩,
    listed h _ (hj.add (Num.const Γ 1))⟩
  exact Row.transformed p given (fun i => l i) hl

theorem alter_word :
    PermList Γ (fun i => (alter (z i) (j i) (l i)).map (z i).group.subtype) := by
  refine cases_word (Dispatch.flag h j hj) ?_ ?_
  · have comms := derived_word h l hl
    have both := comms.append (listed h _ hj)
    apply Word.congr (both.reindex Subtype.val)
    intro i
    simp only [alter,dite_eq_left i.property,List.map_append]
  let e := @Subtype.val α fun i => ¬ Dispatch.comm (z i) (j i)
  apply Word.congr (factors (h.pull e) (fun i => j (e i)) (hj.reindex e)
    (fun i => l (e i)) (hl.reindex e) fun i => i.property)
  intro i
  simp only [alter,dite_eq_right i.property,e]

theorem lower_word :
    PermList Γ (fun i => (lower (z i) (j i) (l i)).map (z i).group.subtype) :=
  Piece.reduced h (fun i => alter (z i) (j i) (l i)) (alter_word h j hj l hl)

end GI.LogSquared.MinimalRAM
end
