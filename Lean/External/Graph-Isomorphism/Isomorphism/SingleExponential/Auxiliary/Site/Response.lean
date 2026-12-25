module

public import Isomorphism.SingleExponential.Auxiliary.Site.Input
public import GIMachine.Auxiliary.SingleExponential.Double.OrbitEntry

@[expose] public section

/-!
# Ordered replies to projected jobs

A projected question starts with a fresh forest on a smaller
domain. Its answer is converted directly into a compressed
restriction on the original translate.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed

abbrev node (w : Site) : Node Forest.history Job.charged := ⟨w.j,w.x⟩

abbrev verdict (w : Site) (r : w.x.Restriction) := Adaptive.verdict w.node r

structure Probe.Ready {α : Type} (Γ : Formula.Context α) (w : α → Site)
    (p : ∀ i, (w i).Probe) : Prop where
  read : Double.Read Γ (fun i => (p i).job)
  degree : Num Γ (fun i => (p i).job.degree)
  budget : Num Γ (fun i => 2 ^ (p i).job.degree)
  back : ∀ {β : Type} (e : β → α) (r : ∀ j, (p (e j)).job.q.Reply),
    Word (Γ.reindex e) (fun j => Solvable.reply (p (e j)).job.u (r j).answer) →
    Word (Γ.reindex e) (fun j => (w (e j)).verdict ((p (e j)).convert (r j)))

end GI.RAM.Auxiliary.SingleExponential.Double.Site

namespace GI.RAM.Auxiliary.SingleExponential.Double.OrbitEntry

theorem ordinary_verdict {P : Type 1} (a : OrbitEntry P) (w : Site) (r : w.x.Restriction) :
    Adaptive.verdict (a.ordinary w.j w.x) r = w.verdict r := by
  cases r <;> rfl

end GI.RAM.Auxiliary.SingleExponential.Double.OrbitEntry
