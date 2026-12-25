module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Head

@[expose] public section

/-!
# Recovering the interrupt by bounded iteration of the denominator
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

def inspect (hs : N.action.Simple) (hn : 0 < N.dimension) (B : N.NormalNode) :
    N.Inspection (N.action.layerCenter (listGroup B.gens)) :=
  letI : (listGroup B.gens).Normal := B.generated.symm ▸ B.normal
  N.inspectLayer B.gens hs hn

def interruption (hs : N.action.Simple) (hn : 0 < N.dimension) (B : N.NormalNode) :
    Option N.StrictRestriction :=
  match inspect hs hn B with
  | .restrict C => some C
  | .equal _ => none

def nextNode (B : N.NormalNode) (h : B.group ≠ ⊤) :=
  (refineHead N B (B.oneStep N.domain N.gens N.generated h)).upper

def grows (hs : N.action.Simple) (hn : 0 < N.dimension) (B : N.NormalNode) :=
  interruption hs hn B = none ∧ B.group ≠ ⊤

open scoped Classical in
def advance (hs : N.action.Simple) (hn : 0 < N.dimension) (B : N.NormalNode) :=
  if h : grows hs hn B then nextNode B h.2 else B

variable (hs : N.action.Simple) (hn : 0 < N.dimension) (B : N.NormalNode)

theorem stopped (h : ¬grows hs hn B) (i : ℕ) : (advance hs hn)^[i] B = B := by
  apply Function.iterate_fixed
  exact dite_eq_right h

private theorem keep_left {X Y Z : Type*} (f : Y → Z) (x : X ⊕ Y) :
    (x.map id f).getLeft? = x.getLeft? := by
  cases x <;> rfl

theorem scan_interruption (k : ℕ) (hc : Nat.card N.G ≤ 2 ^ k * Nat.card B.group) :
    (scan hs hn k B hc).answer.getLeft? =
      interruption hs hn ((advance hs hn)^[k] B) := by
  induction k generalizing B with
  | zero =>
    rw [scan]
    dsimp only
    split
    · rename_i C he
      have hi : inspect hs hn B = .restrict C := he
      rw [Function.iterate_zero_apply,interruption,hi]
      rfl
    · rename_i h he
      have hi : inspect hs hn B = .equal h := he
      rw [Function.iterate_zero_apply,interruption,hi]
      split
      · rfl
      · contradiction
  | succ k ih =>
    rw [scan]
    dsimp only
    split
    · rename_i C he
      have hi : inspect hs hn B = .restrict C := he
      have no : ¬grows hs hn B := by simp [grows,interruption,hi]
      rw [stopped hs hn B no,interruption,hi]
      rfl
    · rename_i h he
      have hi : inspect hs hn B = .equal h := he
      split
      · rename_i ht
        have no : ¬grows hs hn B := fun w => w.2 ((atTop B).mp ht)
        rw [stopped hs hn B no,interruption,hi]
        rfl
      · rename_i ht
        have ok : grows hs hn B := ⟨by rw [interruption,hi],mt (atTop B).mpr ht⟩
        rw [Function.iterate_succ_apply,show advance hs hn B = _ from dite_eq_left ok]
        simp only [Ledger.extend,keep_left]
        apply ih


def node (N : Frame.{0,0} p P d) (hs : N.action.Simple) (hn : 0 < N.dimension) (i : ℕ) :=
  (advance hs hn)^[i] (Search.Node.bot _ _)

theorem search_interruption :
    (search N hs hn).answer.getLeft? =
      interruption hs hn (node N hs hn (Fintype.card P ^ 2)) := by
  simp only [search,Ledger.map,keep_left,node]
  exact scan_interruption hs hn _ _ _

end GI.Vector.Affine.Frame.Chief
