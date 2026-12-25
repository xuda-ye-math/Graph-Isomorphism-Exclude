module

public import GIReduce.Bound.Height.Detect.Size

@[expose] public section

/-!
# Total three-cycle search without an alternating promise

The recursive search on maximal subgroups only needs the alternating
model to prove coverage of three-cycles. On groups with no such model
the search may fail safely. Check the factorial order and nontriviality
of each perfect residual before descending. Enumeration remains
polynomial even on the negative branch of recognition.
-/

namespace GI.Height.Compute.Detect

open Service Tables.Fixed Tables.Fixed.Recognition

section

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G] [Nontrivial G]
    {k v : ℕ} (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (he : degree? (D.order s) (k+1) = some v)
    (hl : limit v < D.order (maximal D s hs))

include he hl in
theorem large (h : Model G (k+1)) :
    limit (degree D s hs h).val < D.order (maximal D s hs) := by
  rwa [Option.some.inj ((degree_some D s hs h).symm.trans he)]

def restore (P : Piece (Step.R D s hs) (Fintype.card X)) (Q : Piece P.sub (Fintype.card X))
    (c : Candidates Q.sub k (Fintype.card X)) : Candidates G (k+1) (Fintype.card X) where
  data := c.data.map fun g => g.val.val.val.val
  hits := by
    intro Y a b hv hk e
    have h : Model G (k+1) := ⟨Y,a,b,hv,hk,⟨e⟩⟩
    exact (Step.restore D s hs h P Q c (large D s hs he hl h)).hits Y hv hk e
  bound := by
    rw [List.length_map]
    exact c.bound.trans (listingBound_mono (Nat.le_succ _))

end

def trials {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G] [Nontrivial G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤) :
    (k : ℕ) → Candidates G k (Fintype.card X)
  | 0 => reject (by rintro ⟨Y,a,b,h,h',e⟩; omega)
  | k+1 => by
    match he : degree? (D.order s) (k+1) with
    | none => exact reject (fun h => by rw [degree_some D s hs h] at he; contradiction)
    | some v =>
      let t := maximal D s hs
      if hl : limit v < D.order t then
        let M := Step.M D s hs
        let R := Step.R D s hs
        let u := stable D M (fullList M t rfl) (fullList_eq M t rfl)
        let E := (D.restrict M).restrict R
        have hf : Finite R := Finite.of_injective _ E.faithful
        if hu : 1 < E.order u.val then
          have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp
            (hu.trans_eq (order_eq E u.val u.property.1))
          let P := E.piece u.val u.property.1
          have : Nontrivial P.sub := P.sub.nontrivial_iff_ne_bot.mpr P.ne
          let F := E.restrict P.sub
          let w := fullList P.sub P.gens P.generated
          let Q := F.piece w (fullList_eq _ _ _)
          have : Nontrivial Q.sub := Q.sub.nontrivial_iff_ne_bot.mpr Q.ne
          let l := fullList Q.sub Q.gens Q.generated
          let c := trials (D := F.restrict Q.sub) (s := l) (hs := fullList_eq _ _ _) k
          exact restore D s hs he hl P Q c
        else
          exact reject (fun h => hu (by
            rw [order_eq E u.val u.property.1]
            exact Finite.one_lt_card_iff_nontrivial.mpr
              (Step.nontrivial D s hs h (large D s hs he hl h))))
      else
        exact ⟨Numbering.elements s (D.order s),complete D s hs,
          affordable D s hs he (le_of_not_gt hl)⟩

end GI.Height.Compute.Detect

