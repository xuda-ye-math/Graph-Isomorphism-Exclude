module

public import GIMachine.First.Affine.Chart.Locate.Contract
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Operations used at one stage of the candidate descent

The maximal subgroup and its perfect residual are represented by lists
in the original action degree. The large subgroup test supplies a single
bit. No numerical order is part of this interface.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate

open Formula Image Atom GI.Tables.Fixed.Recognition

def MaximalComputer : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤),
    Num Γ (fun a => (v a).n) → PermList Γ (fun a => (s a).map (v a).act) →
    PermList Γ (fun a => (maximal (v a).D (s a) (hs a)).map (v a).act)

def StableComputer : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (_hs : ∀ a, listGroup (s a) = ⊤),
    Num Γ (fun a => (v a).n) → PermList Γ (fun a => (s a).map (v a).act) →
    PermList Γ (fun a => (NormalList.derived (v a).D.ρ (v a).D.points (s a)
      (Fintype.card (v a).X ^ 2)).map (v a).act)

def BranchComputer : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (d : α → ℕ) (hm : ∀ a, Model (v a).G (d a)),
    Num Γ (fun a => (v a).n) → PermList Γ (fun a => (s a).map (v a).act) →
    Num Γ d → PermList Γ (fun a => (maximal (v a).D (s a) (hs a)).map (v a).act) →
    Num Γ (fun a => bit (limit (degree (v a).D (s a) (hs a) (hm a)).val <
      (v a).D.order (maximal (v a).D (s a) (hs a))))

end GI.RAM.First.Affine.Chart.Locate
