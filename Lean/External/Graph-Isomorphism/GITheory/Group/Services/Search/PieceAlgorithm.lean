module

public import GITheory.Group.Services.Search.Partition

@[expose] public section

/-!
# A normal-piece algorithm for faithful permutation groups

At each degree there is just one recursive call, on a proper subset
or on a strictly smaller quotient of the point domain. A nontrivial
block kernel preserves each block. A trivial block kernel permits
faithful recursion on the blocks themselves.
-/

namespace GI.Service.Domain

open Subgroup

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G] [Nontrivial G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

def step (next : Smaller (Fintype.card X)) : Piece G (Fintype.card X) := by
  have := D.nontrivial
  let P := D.blocks s hs
  let t := P.kernel s
  if hc : Fintype.card (Quotient P.r) < Fintype.card X then
    have he : listGroup t = P.action.toPerm.ker := P.kernel_eq s hs
    if ht : trivial t then
      have hf : Function.Injective P.action.toPerm :=
        (MonoidHom.ker_eq_bot_iff _).mp (he.symm.trans ((trivial_iff _).mp ht))
      exact (next (P.domain hf) s hs hc).weaken hc.le
    else
      let K := P.action.toPerm.ker
      have : Nontrivial K := K.nontrivial_iff_ne_bot.mpr (fun hb =>
        ht ((trivial_iff _).mpr (he.trans hb)))
      let x := D.first
      let E := D.restrict K
      let v := fullList K t he
      exact D.elevate s hs (E.splitStable v (fullList_eq _ _ _) (P.r x) next
        (P.stable x) ⟨x,P.r.refl x⟩ (P.exists_other (D.maximal s hs).proper x))
  else
    have hb : P.r = ⊥ := by
      by_contra hn
      apply hc
      simpa only [Nat.card_eq_fintype_card] using RightAction.blocks_smaller hn
    exact D.primitivePiece s hs next (D.primitive_of_bot s hs hb)

def iterate : (k : ℕ) → Smaller k
  | 0 => fun _ _ _ h => False.elim ((Nat.not_lt_zero _) h)
  | k+1 => fun E l he h => E.step l he fun F t ht hlt =>
    iterate k F t ht (hlt.trans_le (Nat.le_of_lt_succ h))

def piece : Piece G (Fintype.card X) :=
  iterate (Fintype.card X + 1) D s hs (Nat.lt_succ_self _)

end GI.Service.Domain
