module

public import Isomorphism.LogSquared.ClassRAM.Trace

@[expose] public section

/-! # Identifying the filtered indices of the actual strict steps -/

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

theorem selected_cons (x : X) (l : List X) :
    selected D τ (x :: l) =
      if changes D τ (x :: l) ⟨0,by simp⟩ then
        ⟨0,by simp⟩ :: (selected D τ l).map Fin.succ
      else (selected D τ l).map Fin.succ := by
  have e : changes D τ (x :: l) ∘ Fin.succ = changes D τ l := by
    funext j
    exact congrArg (fun a : Link G =>
      decide ((a.low.points D).length ≠ (a.high.points D).length)) (skip τ x l j)
  unfold selected
  rw [show List.finRange (x :: l).length =
    ⟨0,by simp⟩ :: (List.finRange l.length).map Fin.succ from List.finRange_succ,
    List.filter_cons,List.filter_map,e]

theorem trace [Finite X] (bound : Nat.card X ≤ B) (l : List X) :
    links (Star.fixChain D τ bound l) = (selected D τ l).map (edgeAt τ l) := by
  induction l with
  | nil => simp [Star.fixChain,links,selected]
  | cons x l ih =>
    have e : edgeAt τ (x :: l) ∘ Fin.succ = edgeAt τ l := funext (skip τ x l)
    rw [Star.fixChain,extend_links,ih,selected_cons]
    rw [apply_ite (List.map _),List.map_cons,List.map_map,e]
    have he : changes D τ (x :: l) ⟨0,by simp⟩ = true ↔
        (Star.Node.points D (Star.fixed τ (x :: l))).length ≠
          (Star.Node.points D (Star.fixed τ l)).length := by
      unfold changes
      exact decide_eq_true_iff
    rw [if_congr he rfl rfl,ite_not]
    rfl

end GI.LogSquared.Wide.Wire.ClassPlay
end
