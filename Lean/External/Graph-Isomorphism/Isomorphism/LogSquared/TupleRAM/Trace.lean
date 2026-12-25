module

public import Isomorphism.LogSquared.TupleRAM.Projection

@[expose] public section

/-! # Quotient links are the strict images of successive suffix fixers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open CosetPlay Star.Residual
variable {T G X : Type} [Group T] [DecidableEq T] [Group G] [DecidableEq X]
    {B E n m : ℕ} (D : Star.Listing T) (A : Star.Listing G) (φ : G →* T)
    (ho : Function.Surjective φ) (τ : RightAction G (Fin n)) (i : Fin n) (σ : RightAction G X)

def suffixEdge (l : List X) (j : Fin l.length) :=
  imageLink A φ (ClassPlay.edgeAt σ l j)

def closing (l : List X) : Link T :=
  imageLink A φ ⟨last τ i σ l,Star.fixed σ l,inside τ i σ l⟩

def slot (l : List X) : Fin (l.length+1) → Link T :=
  Fin.cases (closing A φ τ i σ l) (suffixEdge A φ σ l)

def kept (l : List X) : List (Fin (l.length+1)) :=
  (List.finRange (l.length+1)).filter (strict D ∘ slot A φ τ i σ l)

variable [Finite X] (hw : Nat.card X ≤ B)
include ho hw

theorem suffix_links (l : List X) :
    projected D A φ ho (Star.fixChain A σ hw l) =
      ((List.finRange l.length).map (suffixEdge A φ σ l)).filter (strict D) := by
  induction l with
  | nil => rw [Star.fixChain]; exact projected_full D A φ ho (S := Star.fixed σ []) rfl
  | cons x l ih =>
    have e : suffixEdge A φ σ (x::l) ∘ Fin.succ = suffixEdge A φ σ l :=
      funext fun j => congrArg (imageLink A φ) (ClassPlay.skip σ x l j)
    rw [Star.fixChain,projected_step,ih,show List.finRange (x::l).length =
      ⟨0,by simp⟩ :: (List.finRange l.length).map Fin.succ from List.finRange_succ,
      List.map_cons,List.map_map,e,List.filter_cons]
    rfl

theorem finish_links (l : List X) (h : Good τ i σ l B E) :
    projected D A φ ho (finish A τ i σ hw l h).chain =
      (kept D A φ τ i σ l).map (slot A φ τ i σ l) := by
  have e : slot A φ τ i σ l ∘ Fin.succ = suffixEdge A φ σ l := by
    funext j
    simp [slot]
  change projected D A φ ho (Star.extend A (inside τ i σ l) h.step (Star.fixChain A σ hw l)) = _
  rw [projected_step,suffix_links,kept,← List.filter_map,List.finRange_succ,
    List.map_cons,List.map_map,e,List.filter_cons]
  rfl

end GI.LogSquared.Wide.Wire.TuplePlay
end
