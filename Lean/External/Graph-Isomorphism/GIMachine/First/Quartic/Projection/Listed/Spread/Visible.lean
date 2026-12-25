module

public import GIMachine.First.Quartic.Projection.Listed.Model
public import GIMachine.First.Quartic.Projection.Cyclic.Matches
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# Recovering the permutation of slots

The formula may see the outer permutation through any uniform
procedure on the source table. In the numbered wreath representation
the first block already contains all the required images.
-/

namespace GI.RAM.QuarticProjection.Listed.Spread

open Formula First

variable {α : Type} {Γ : Context α}

def Visible (Γ : Context α) (M : α → Model) : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ b, (M (e b)).S, Scan.Table Δ (fun b => (M (e b)).u (g b)) →
      Scan.Table Δ (fun b => ((M (e b)).w (g b)).outer)

structure Outer (M : Model) : Prop where
  le : M.q ≤ M.n
  apply : ∀ (g : M.S) (i : Fin M.q), (M.u g (Fin.castLE le i)).val = ((M.w g).outer i).val

theorem outer_model {d : ℕ} (t : Faithful.TopQuestion d) : Outer (model t) := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  intro g i
  let f := Wreath.blockNumbering t.q t.J.degree
  change (f.permCongr (Wreath.faithful (Fin t.q) t.J.cover.group.subtype g)
    (f (.inl i))).val = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem visible (M : α → Model) (hout : ∀ a, Outer (M a))
    (hq : Num Γ (fun a => (M a).q)) : Visible Γ M := by
  intro β Δ e inc g hg
  let k := fun b => (M (e b)).q
  apply Scan.table (hq.weaken inc)
  apply ((hg.liftFin k).apply
    (j := fun z => Fin.castLE (hout (e z.1)).le z.2) (Num.finIndex Δ k)).congr
  exact fun z => (hout (e z.1)).apply _ _

end GI.RAM.QuarticProjection.Listed.Spread
