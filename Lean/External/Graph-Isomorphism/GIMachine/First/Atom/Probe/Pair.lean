module

public import GIMachine.First.Atom.Probe.Fix

@[expose] public section

/-!
# Orbit representatives and stabilizers of ordered pairs

A representative is selected by its two image labels, combined in
a single field with radix equal to the original degree. The product
action uses the square degree solely for the orbit traversal bound.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    (x y : ∀ a, (v a).X) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hy : Num Γ (fun a => ((v a).e (y a)).val))

include hn hs hx hy

theorem pairList :
    PermList Γ (fun a => ((v a).D.pairList (s a) (x a) (y a)).map (v a).act) :=
  fix v (fun a => (v a).D.fix (x a) (s a)) y hn (fix v s x hn hs hx) hy

theorem pairReps :
    PermList Γ (fun a => ((v a).D.pairReps (s a) (x a) (y a)).map (v a).act) := by
  let k := fun a g => (finProdFinEquiv
    ((v a).e ((v a).D.ρ.act (x a) g), (v a).e ((v a).D.ρ.act (y a) g))).val
  refine orbitOf v s (X := fun a => (v a).X × (v a).X)
    (fun a => (v a).D.ρ.prod (v a).D.ρ) (fun a => (x a, y a)) k ?_ hn ?_ hs ?_
  · intro a g h
    simp only [k, Fin.val_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq, RightAction.prod_act]
  · apply (hn.mul hn).congr
    intro a
    rw [Fintype.card_prod, (v a).size]
  · intro β Δ e r hr g hg
    have left := label v x hn hx Δ e r hr g hg
    have right := label v y hn hy Δ e r hr g hg
    exact right.add ((hn.pull e r hr).mul left)

end GI.RAM.First.Atom.Probe
