module

public import Isomorphism.LogSquared.AlphabetRAM.Enumeration

@[expose] public section

/-! # Computing every element without materializing the cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


namespace Elements

open GI.LogSquared.Wide.BuildChain GI.Tables.Fixed
open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}

variable {b : α → ℕ}

theorem read (x : Explicit.Wire.Given Γ u) (cap : Num Γ b)
    (bound : ∀ i, Nat.card (u i).denote ≤ b i) :
    PermList Γ (fun i => (reps (u i)).map (u i).group.subtype) := by
  let w := fun i => Morphism.view (u i)
  let : ∀ i, Finite (w i).G := fun i => inferInstanceAs (Finite (u i).group)
  have lo : Given Γ w (fun i => lower (u i)) :=
    Atom.Pointwise.reduced w (fun i => (u i).relations) x.degree
      (Morphism.tables _ x.relations)
  have hi : Given Γ w (fun i => upper (u i)) :=
    Atom.Pointwise.reduced w (fun i => (u i).generators) x.degree
      (Morphism.tables _ x.gens)
  have word := Wide.Wire.TablesRun.Refinement.roster w (fun i => lower (u i))
    (fun i => upper (u i)) x.degree lo hi cap (fun _ => le_top)
    (fun i => (span (u i)).le.trans (bound i))
  apply Word.congr word
  intro i
  simp only [w,Morphism.action]
  rfl

theorem atIndex (x : Explicit.Wire.Given Γ u)
    (hr : PermList Γ (fun i => (reps (u i)).map (u i).group.subtype))
    (l : ∀ i, Fin (reps (u i)).length) (hl : Num Γ (fun i => (l i).val)) :
    Scan.Table Γ (fun i => (u i).group.subtype ((reps (u i)).get (l i))) :=
  Atom.Probe.get (l := fun i => reps (u i))
    (f := fun i => (u i).group.subtype) hr x.degree (i := l) hl

end Elements

end GI.LogSquared.Alphabet
end
