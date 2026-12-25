module

public import Isomorphism.LogSquared.FrameRAM.Merge
public import GIMachine.Quartic.Solvable.Selection.Cosets
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.Conjugates

@[expose] public section

/-! # Compute a transversal when the solvable subgroup index fits the allowance -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

theorem Data.smallIndex (h : Data Γ a) (s : ∀ i, List (a i).H)
    (sol : ∀ i, Group.IsSolvable (listGroup (s i)))
    (ls : PermList Γ (fun i => (s i).map (a i).act))
    {cap : α → ℕ} (hc : Num Γ cap)
    (hi : ∀ i, (listGroup (s i)).index ≤ cap i) : Solved Γ a := by
  let _ : ∀ i, Finite (a i).H := fun i => Finite.of_injective _ (a i).faithful
  let _ : ∀ i, DecidableEq (a i).H := fun i => (a i).faithful.decidableEq
  let D := fun i => (a i).v.domain
  let r := fun i => transversals (a i).seeds (cap i) (D i).ρ (D i).points
    (D i).faithful (D i).covers (s i)
  refine h.cover s r sol (fun i => (transversals_spec _ _ (D i).ρ (D i).points
    (D i).faithful (D i).covers (s i) (a i).seed_top (hi i)).2) ls ?_
  exact Solvable.Selection.tails_word (fun i => listGroup (s i)) (fun i => (a i).act)
    (fun i => (a i).seeds) (fun i => Sift.fastMember (D i).ρ (D i).points (s i))
    (fun i => Sift.fastMember_correct _ (D i).faithful _ (D i).covers (s i))
    h.degree hc h.seeds hi (SelectionRAM.coset_matches (fun i => (a i).act)
      (fun i => (a i).faithful) s h.degree ls)

end Node

end GI.LogSquared.FrameRAM
end
