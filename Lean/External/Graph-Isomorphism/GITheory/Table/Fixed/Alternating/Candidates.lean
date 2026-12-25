module

public import GITheory.Table.Fixed.Alternating.Child

@[expose] public section

/-!
# Deterministic three-cycle candidates

A single descent chain leads to an affordable regular orbit. The
output list contains a genuine three-cycle under every natural model,
including both possibilities for a six-letter model.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Service

def candidates {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤) :
    (k : ℕ) → Model G k → Candidates G k (Fintype.card X)
  | 0,h => by
    have hf : False := by
      obtain ⟨Y,_,_,hv,h₀,_⟩ := h
      omega
    exact hf.elim
  | k+1,h => by
    have := h.nontrivial
    let t := maximal D s hs
    if hl : limit (degree D s hs h).val < D.order t then
      let M := Step.M D s hs
      let R := Step.R D s hs
      let u := stable D M (fullList M t rfl) (fullList_eq M t rfl)
      let E := (D.restrict M).restrict R
      have : Nontrivial R := Step.nontrivial D s hs h hl
      let P := E.piece u.val u.property.1
      have : Nontrivial P.sub := P.sub.nontrivial_iff_ne_bot.mpr P.ne
      let F := E.restrict P.sub
      let v := fullList P.sub P.gens P.generated
      let Q := F.piece v (fullList_eq _ _ _)
      let l := fullList Q.sub Q.gens Q.generated
      have hc := Step.child D s hs h hl P Q
      let c := candidates (D := F.restrict Q.sub) (s := l) (hs := fullList_eq _ _ _) k hc
      exact Step.restore D s hs h P Q c hl
    else
      exact ⟨Numbering.elements s (D.order s),complete D s hs,affordable D s hs h (le_of_not_gt hl)⟩

end GI.Tables.Fixed.Recognition
