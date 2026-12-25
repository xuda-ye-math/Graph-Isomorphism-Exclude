module

public import Isomorphism.LogSquared.AffineRAM.Origin

@[expose] public section

/-! # Uniform irreducible affine transport from ordinary vector comparisons -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.RAM.Quartic
open GI.LogSquared.Affine (Rows)
open GI.LogSquaredBudget (domain domain_le product sum power)
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

namespace Linear
variable (L : Linear K j) (main : GI.CFSG) (u : Leaf j) (o : Origin u) (w : u.x.Seed)

open GI.RAM.First.Quartic.Inflation.Affine
namespace Render
variable {u : α → Leaf j} (o : ∀ i, Origin (u i)) (h : reading Γ u)
include h

theorem search (hn : ∀ i, (u i).x.origin = none) :
    Plays Γ (fun i => (L.solve main (u i) (o i)).log)
      (fun i => (L.solve main (u i) (o i)).output) := by
  let t := fun i => first (u i) (hn i)
  apply Plays.cases (Data.seedFlag t (wire h hn))
  · let e := @Subtype.val α (fun i => (t i).isRight = true)
    have hex (i : {i // (t i).isRight = true}) : ∃ w, t (e i) = .inr w := by
      have hi : (t (e i)).isRight = true := i.property
      cases eq : t (e i) <;> rw [eq] at hi
      · contradiction
      · exact ⟨_,rfl⟩
    choose w hw using hex
    exact found L main (fun i => o (e i)) (h.change e id (fun _ _ => rfl))
      (fun i => hn (e i)) w hw
  let e := @Subtype.val α (fun i => ¬(t i).isRight = true)
  have hex (i : {i // ¬(t i).isRight = true}) : ∃ b, t (e i) = .inl b := by
    have hi : ¬(t (e i)).isRight = true := i.property
    cases eq : t (e i) <;> rw [eq] at hi
    · exact ⟨_,rfl⟩
    · exact (hi rfl).elim
  choose b hb using hex
  exact hit L main (fun i => o (e i)) (h.change e id (fun _ _ => rfl)) (fun i => hn (e i)) b hb

theorem solve :
    Plays Γ (fun i => (L.solve main (u i) (o i)).log)
      (fun i => (L.solve main (u i) (o i)).output) := by
  apply Plays.cases h.data.originFlag
  · let e := @Subtype.val α (fun i => (u i).x.origin.isSome = true)
    choose v hv using fun i => Option.isSome_iff_exists.mp
      (show (u (e i)).x.origin.isSome = true from i.property)
    exact fixed L main (fun i => o (e i)) (h.change e id (fun _ _ => rfl)) v hv
  let e := @Subtype.val α (fun i => ¬(u i).x.origin.isSome = true)
  exact search L main (fun i => o (e i)) (h.change e id (fun _ _ => rfl))
    (fun i => Option.not_isSome_iff_eq_none.mp i.property)

end Render

def simple : Simple K j where
  l := L.depth
  a := L.debit
  b := L.credit
  run := L.solve main
  play _ := Render.solve L main
  priced := L.bill main

end Linear

end GI.LogSquared.ProjectionRAM.ModuleStep
end
