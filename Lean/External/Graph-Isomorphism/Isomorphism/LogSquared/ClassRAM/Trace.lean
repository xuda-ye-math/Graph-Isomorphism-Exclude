module

public import Isomorphism.LogSquared.ClassRAM.Stabilizer
public import Isomorphism.LogSquared.CosetRAM.Steps

@[expose] public section

/-! # Removing equal steps from a pointwise stabilizer chain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open CosetPlay
variable {G X : Type} [Group G] [DecidableEq X] {B : ℕ}
    (D : Star.Listing G) (τ : RightAction G X)

omit [DecidableEq X] in
theorem cast_links {S U : Star.Node G} (e : S = U) (C : Star.Chain B S) :
    links (e ▸ C : Star.Chain B U) = links C := by
  subst U
  rfl

omit [DecidableEq X] in
theorem extend_links {S U : Star.Node G} (le : S.group ≤ U.group)
    (hw : S.group.relIndex U.group ≤ B) (C : Star.Chain B U) :
    links (Star.extend D le hw C) =
      if (S.points D).length = (U.points D).length then links C
      else ⟨S,U,le⟩ :: links C := by
  unfold Star.extend
  split
  · exact cast_links _ _
  rfl

def edgeAt (l : List X) (j : Fin l.length) : Link G where
  low := Star.fixed τ (l.drop j.val)
  high := Star.fixed τ (l.drop (j.val+1))
  le := by
    rw [List.drop_eq_getElem_cons j.isLt]
    exact inf_le_left

def changes (l : List X) (j : Fin l.length) : Bool :=
  decide (((edgeAt τ l j).low.points D).length ≠ ((edgeAt τ l j).high.points D).length)

def selected (l : List X) := (List.finRange l.length).filter (changes D τ l)

theorem skip (x : X) (l : List X) (j : Fin l.length) :
    edgeAt τ (x::l) j.succ = edgeAt τ l j := by
  simp only [edgeAt,Fin.val_succ,List.drop_succ_cons]

end GI.LogSquared.Wide.Wire.ClassPlay
end
