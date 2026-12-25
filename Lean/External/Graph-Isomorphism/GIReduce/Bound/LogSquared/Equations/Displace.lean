module

public import GIReduce.Bound.LogSquared.Equations.Checked

@[expose] public section

/-!
# Calling the comparison service only after a successful rectangle test
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
variable {p l s M : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N}
    {seed : x.Seed} (D : Affine.Rows seed l) (T : Numbered d s N.G)
    (L : Fin l → Fin l → N.Raw)

abbrev Service (R : Frame j) (c : Rules) (w u M work calls : ℕ) :=
  ∀ a : Tables.Input N.G, a.measure T ≤ M^14 → Focused.Match R c w u work calls s a

variable (h : Room s l M T.gens.length) (A : Service T R c w u M work calls) (fee : ℕ)

def solveRows : Dialogue R c w u N.Raw :=
  .charge fee (if ok : accepted D T L = true then
    (A (table D T L ok) (table_size D T L ok h)).body
  else .done none)

variable (f : Inputs R c w u)

theorem solveRows_price :
    let Q := solveRows D T L h A fee
    Q.localCost f ≤ fee + work ∧ (Q.requests f).length ≤ calls := by
  dsimp only [solveRows, Query.localCost, Query.requests]
  split
  · rename_i ok
    have hp := (A _ (table_size D T L ok h)).priced f
    exact ⟨Nat.add_le_add_left hp.1 _,hp.2⟩
  exact ⟨Nat.add_le_add_left (Nat.zero_le _) _,Nat.zero_le _⟩

theorem solveRows_exact (hs : N.action.Simple) (hl : Accurate D L)
    (hf : Checks f (solveRows D T L h A fee)) :
    let z := (solveRows D T L h A fee).run f
    Exact z x.solutions ∧ Compact s z := by
  rw [solveRows,dite_eq_left (accepts D T L hl)] at hf ⊢
  have hx := (A _ (table_size D T L (accepts D T L hl) h)).exact f hf
  exact ⟨hx.1.trans (table_exact D T L _ hs hl),hx.2⟩


end GI.LogSquared.Wide.Equations
end
