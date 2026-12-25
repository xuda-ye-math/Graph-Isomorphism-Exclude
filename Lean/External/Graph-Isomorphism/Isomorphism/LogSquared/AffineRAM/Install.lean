module

public import Isomorphism.LogSquared.AffineRAM.Empty

@[expose] public section

/-! # Full affine descent from the irreducible case at log-squared cost -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation

namespace Simple
variable (E : Simple K j)

def full (x : Problem j) (u : Chief.FromCover x.M x.N) : Answer x :=
  if h : 0 < x.M.dimension then Split.positive E ⟨x,h⟩ u else Split.zero x h

theorem code (x : α → Problem j) (u : ∀ i, Chief.FromCover (x i).M (x i).N)
    (h : Inputs Γ x) :
    Plays Γ (fun i => (E.full (x i) (u i)).log) (fun i => (E.full (x i) (u i)).output) := by
  let P := fun i => 0 < (x i).M.dimension
  have hd := (Problem.read x h.payload).2.dimension
  have flag : Num Γ (fun i => bit (P i)) := by
    apply (bit_not (bit_isZero hd)).congr
    intro i
    exact congrArg bit (propext Nat.pos_iff_ne_zero.symm)
  apply Plays.cases flag
  · let f := @Subtype.val α P
    let z : {i // P i} → Positive j := fun i => ⟨x (f i),i.property⟩
    have data : Inputs (Γ.reindex f) (fun i => (z i).toProblem) :=
      ⟨h.degree.reindex f,h.scale.reindex f,h.payload.reindex f⟩
    apply (Split.run E (x := z) (fun i => u (f i)) data).congr
    · intro i
      rw [full,dite_eq_left i.property]
    · intro i
      rw [full,dite_eq_left i.property]
  · let f := @Subtype.val α (fun i => ¬ P i)
    apply (Plays.done (Split.empty (z := fun i => x (f i)) (h.payload.reindex f))).congr
    · intro i
      rw [full,dite_eq_right i.property]
      rfl
    · intro i
      rw [full,dite_eq_right i.property,Split.zero_eq]

def routine : Routine K j where
  l := E.l
  a := E.a
  b := E.b + 6
  run := E.full
  play := E.code
  priced x u := by
    unfold full
    split
    next h => exact Split.price E ⟨x,h⟩ u
    exact ⟨Nat.zero_le _,by intro _ hl;contradiction⟩

end Simple

end GI.LogSquared.ProjectionRAM.ModuleStep
end
