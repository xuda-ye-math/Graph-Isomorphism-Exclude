module

public import Isomorphism.LogSquared.AffineRAM.Solve

@[expose] public section

/-! # Read the fixed point or recover an ordered nonprincipal seed -/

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

theorem fixed (v : ∀ i, (u i).M.V) (hv : ∀ i, (u i).x.origin = some (v i)) :
    Plays Γ (fun i => (L.solve main (u i) (o i)).log)
      (fun i => (L.solve main (u i) (o i)).output) := by
  have t := L.play u o h v (fun i => (u i).x.target + v i)
    (h.data.originRow v hv) (h.data.shiftedRow v hv)
  have z : Plays Γ (fun i => (L.translated (u i) (o i) (v i) (hv i)).log)
      (fun i => (L.translated (u i) (o i) (v i) (hv i)).output) := by
    apply t.finish
    intro β f a
    exact Nonprincipal.finish (fun i => (u (f i)).view) (fun i => (u (f i)).x)
      (fun i => (L.entry (u (f i)) (o (f i)) (v (f i)) ((u (f i)).x.target + v (f i))).answer)
      (fun i => (L.entry (u (f i)) (o (f i)) _ _).exact.trans
        ((u (f i)).x.linear_fiber (hv (f i))).symm) (h.data.degree.reindex f) a
  exact z.congr (fun i => congrArg Answer.log (L.move main (u i) (o i) (v i) (hv i)).symm)
    (fun i => congrArg Answer.output (L.move main (u i) (o i) (v i) (hv i)).symm)

variable (hn : ∀ i, (u i).x.origin = none)

theorem wire : Word Γ (fun i => Nonprincipal.dispatch (u i).u (first (u i) (hn i))) :=
  Nonprincipal.first h.data (fun i => (u i).view) (fun i => (u i).hs)
    (fun i => (u i).x.origin_none (hn i))

theorem found (w : ∀ i, (u i).x.Seed) (hw : ∀ i, first (u i) (hn i) = .inr (w i)) :
    Plays Γ (fun i => (L.solve main (u i) (o i)).log)
      (fun i => (L.solve main (u i) (o i)).output) := by
  have a := h.data.firstSeed (fun i => first (u i) (hn i)) (wire h hn)
    (fun i => (u i).view) w hw
  have g : Marked.Data Γ (fun i => marked (u i) (w i)) := ⟨⟨a⟩,h.degree,h.scale⟩
  apply (seeded L main o w h g (fun i => (u i).x.origin_none (hn i))).congr
  · intro i; rw [L.zero _ _ _ (hn i),hw i]; rfl
  intro i; rw [L.zero _ _ _ (hn i),hw i]; rfl

theorem hit (b : ∀ i, (u i).x.Reply) (hb : ∀ i, first (u i) (hn i) = .inl (b i)) :
    Plays Γ (fun i => (L.solve main (u i) (o i)).log)
      (fun i => (L.solve main (u i) (o i)).output) := by
  have a := Data.firstHit (fun i => first (u i) (hn i)) (wire h hn) b hb
  apply (Plays.done a).congr
  · intro i; rw [L.zero _ _ _ (hn i),hb i]; rfl
  intro i; rw [L.zero _ _ _ (hn i),hb i]; rfl

end Render
end Linear

end GI.LogSquared.ProjectionRAM.ModuleStep
end
