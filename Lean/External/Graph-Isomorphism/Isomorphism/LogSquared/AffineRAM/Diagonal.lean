module

public import Isomorphism.LogSquared.AffineRAM.Table
public import Isomorphism.LogSquared.AffineRAM.Sift

@[expose] public section

/-! # Restore the complete affine answer on the original permutation cover -/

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

abbrev allowed := (rows main u w).allowed (L.entry u o)
abbrev image := u.M.image (rows main u w).diagonal

def last := Intersection.log K (image main u w) (rows main u w).two (L.allowed main u o w)

theorem restore (b : Option (GeneratorCoset (Perm (Rows.width (size main u w))))) :
    (Lifts.compute u.u (MonoidHom.id _) u.view.faithful Function.injective_id
      (rows main u w).diagonal u.M.gens).pullAnswer 1
        (b.bind fun t => Intersection.result K (image main u w) t (rows main u w).two) =
      b.bind ((rows main u w).pull K) := by
  erw [← u.view.lifts_eq (rows main u w).diagonal]
  cases b <;> rfl

def seeded (hn : ¬ Principal u.M.action u.x.f) : Answer u.toProblem :=
  ⟨(rows main u w).reply (L.entry u o) K u.hs hn,L.batch main u o w ++ L.last main u o w⟩


open GI.RAM.First.Quartic.Inflation.Affine
namespace Render
variable {u : α → Leaf j} (o : ∀ i, Origin (u i)) (w : ∀ i, (u i).x.Seed)
    (h : reading Γ u) (hw : Marked.Data Γ (fun i => marked (u i) (w i)))
include hw

include h

theorem diagonal (b : Word Γ (fun i => Meet.tag (L.allowed main (u i) (o i) (w i)))) :
    Plays Γ (fun i => L.last main (u i) (o i) (w i))
      (fun i => reply (u i).u
        ((rows main (u i) (w i)).result (L.entry (u i) (o i)) K)) := by
  have d := hw.count main
  apply (Intersection.paired K (fun i => (u i).M.gens) (fun i => (u i).u)
    (fun i => (rows main (u i) (w i)).diagonal) (fun i => (u i).view.faithful)
    h.data.degree (d.add (d.mul d)) (fun i => (rows main (u i) (w i)).two)
    hw.seed.perms (columns main w hw).2 (fun i => L.allowed main (u i) (o i) (w i)) b).congr
    (fun _ => rfl)
  exact fun i => congrArg (reply (u i).u)
    (restore (K := K) main (u i) (w i) (L.allowed main (u i) (o i) (w i)))

theorem seeded (hn : ∀ i, ¬ Principal (u i).M.action (u i).x.f) :
    Plays Γ (fun i => (L.seeded main (u i) (o i) (w i) (hn i)).log)
      (fun i => (L.seeded main (u i) (o i) (w i) (hn i)).output) := by
  apply (table L main o w h hw).bind (r := fun i => L.last main (u i) (o i) (w i))
  intro β f b
  have k := hw.pull (Δ := Γ.reindex f) f id (fun _ _ => rfl)
  have p := h.change (Δ := Γ.reindex f) f id (fun _ _ => rfl)
  apply (diagonal L main (fun i => o (f i)) (fun i => w (f i)) p k b).finish
  intro γ e a
  let z := f ∘ e
  exact Nonprincipal.finish (fun i => (u (z i)).view) (fun i => (u (z i)).x)
    (fun i => (rows main (u (z i)) (w (z i))).result (L.entry (u (z i)) (o (z i))) K)
    (fun i => (rows main (u (z i)) (w (z i))).correct
      (L.entry (u (z i)) (o (z i))) K (u (z i)).hs (hn (z i))) (p.data.degree.reindex e) a

end Render
end Linear

end GI.LogSquared.ProjectionRAM.ModuleStep
end
