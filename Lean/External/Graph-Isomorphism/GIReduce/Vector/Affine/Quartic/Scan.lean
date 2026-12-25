module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Ledger

@[expose] public section

/-!
# Chief search with an inspection at every normal node

Test the center before growing the current node. A larger center interrupts
the scan with a strict restriction. Otherwise the ambient generators decide
whether to stop. Each new chief link at least doubles the subgroup order,
including when the abelian head first needs refinement.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Service

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

theorem atTop (B : N.NormalNode) : B.includes N.domain N.gens ↔ B.group = ⊤ := by
  rw [B.includes_iff,N.generated,top_le_iff]

def scan (hs : N.action.Simple) (hn : 0 < N.dimension) (k : ℕ) (B : N.NormalNode)
    (hc : Nat.card N.G ≤ 2 ^ k * Nat.card B.group) :
    Ledger N (Tail.n (B := B)) k := by
  have : (listGroup B.gens).Normal := B.generated.symm ▸ B.normal
  match N.inspectLayer B.gens hs hn with
  | .restrict C => exact Ledger.interrupted C
  | .equal he =>
    rw [B.generated] at he
    if ht : B.includes N.domain N.gens then
      exact Ledger.terminal ((atTop B).mp ht) he
    else
      have hp : B.group ≠ ⊤ := mt (atTop B).mpr ht
      cases k with
      | zero =>
        rw [pow_zero,one_mul] at hc
        exact False.elim (hp (B.group.eq_top_of_card_eq
          (le_antisymm B.group.card_le_card_group hc)))
      | succ k =>
        let u := B.oneStep N.domain N.gens N.generated hp
        let r := refineHead N B u
        have h : Nat.card N.G ≤ 2 ^ k * Nat.card r.upper.group := by
          rw [pow_succ,mul_assoc] at hc
          exact hc.trans (Nat.mul_le_mul_left _ (subgroup_doubles r.link.chief.strict))
        let next := scan hs hn k r.upper h
        exact next.extend r.link he u.steps r.tests u.bound r.bound

def search (N : Frame.{0,0} p P d) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    Ledger N (Chief.n (N := N)) (Fintype.card P ^ 2) := by
  let B : N.NormalNode := Search.Node.bot _ _
  let L := scan hs hn (Fintype.card P ^ 2) B
    ((card_bound N).trans (Nat.le_mul_of_pos_right _ Nat.card_pos))
  exact L.map (fun T => T.complete rfl hs hn) (fun _ => rfl)

end GI.Vector.Affine.Frame.Chief
