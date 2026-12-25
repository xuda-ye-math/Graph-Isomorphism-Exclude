module

public import GIMachine.First.Affine.Chart.Locate.Score
public import GIMachine.First.Atom.Prime.Pick

@[expose] public section

/-!
# Identifying the first passing candidate

The search over the concatenated lists has the same first hit as
the short search followed by the conditional exhaustive search.
The comparison with the candidate scores is valid even if the
short search already succeeds.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate

open GI.Tables.Fixed.Recognition GI.Tables.Label.Decode

theorem pick_bool {X : Type} (l : List X) (p : X → Bool) (h : ∃ x ∈ l, p x = true) :
    l.find? p = some (Service.pick l (fun x => p x = true) h).val := by
  simpa using Atom.pick_find l (fun x => p x = true) h

variable (v : Atom.View) (s : List v.G) (hs : listGroup s = ⊤) (d : ℕ)
    (hm : Natural v.G d)

def terms :=
  trials s ++ (candidates v.D s hs d (model hm)).data

def criterion := test s (degree v.D s hs (model hm)).val d (v.D.order s)

theorem marker :
    (terms v s hs d hm).find? (criterion v s hs d hm) =
      some (locate v.D s hs hm).marker := by
  unfold locate
  dsimp only
  rw [terms,List.find?_append,criterion]
  split
  · rename_i g hg
    change _ = some g
    rw [hg]
    rfl
  · rename_i hg
    rw [hg,Option.none_or]
    refine pick_bool _ _ ?_
    obtain ⟨w,hw,hd,⟨e⟩⟩ := id hm
    have : Finite v.G := Finite.of_injective _ v.faithful
    obtain ⟨g,hg',h3⟩ := (candidates v.D s hs d (model hm)).hits (Fin w)
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact hd) e
    refine ⟨g,hg',?_⟩
    have hdg := degree_eq v.D s hs (model hm) (Y := Fin w) (by rw [Fintype.card_fin]; omega) e
    rw [hdg,Fintype.card_fin,order_eq v.D s hs]
    exact accepts s hs hw hd e g h3

theorem criterion_iff (g : v.G) :
    criterion v s hs d hm g = true ↔
      ∀ r ∈ terms v s hs d hm, score s d g ≤ score s d r := by
  have : Finite v.G := Finite.of_injective _ v.faithful
  have hit : ∃ r ∈ terms v s hs d hm, criterion v s hs d hm r = true :=
    ⟨_, List.mem_of_find?_eq_some (marker v s hs d hm), List.find?_some (marker v s hs d hm)⟩
  obtain ⟨w,hw,_,⟨e⟩⟩ := id hm
  have he : (degree v.D s hs (model hm)).val = w :=
    (degree_eq v.D s hs (model hm) (Y := Fin w) (by rw [Fintype.card_fin]; omega) e).trans
      (Fintype.card_fin _)
  simp only [criterion,he,order_eq v.D s hs] at hit ⊢
  exact least s hs hw e _ hit g

end GI.RAM.First.Affine.Chart.Locate
