module

public import Isomorphism.LogSquared.CentralRAM.Restarts

@[expose] public section

/-! # One compact packing and one settled series at precisely the same leaf -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Survey
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.Vector.Affine.Frame.Chief (search Settled)
open scoped IsMulCommutative
variable (main : GI.CFSG) (r : ℕ) (u : Leaf j)

structure Ready (r : ℕ) (u : Leaf j) where
  small : Pack (Position.first u).node Chief.tablePower r
  series : u.M.Chief

def ok (w : Ready r u) : Prop :=
  attempt main r u = .packed w.small ∧ (search u.M u.hs u.hn).answer = .inr w.series

theorem exists_ready (h : interrupt main r u = none) : ∃ w, ok main r u w := by
  unfold interrupt at h
  cases e : attempt main r u with
  | restrict C => rw [e] at h; contradiction
  | packed B =>
    rw [e,interruptFor] at h
    cases t : (search u.M u.hs u.hn).answer with
    | inl C => rw [t] at h; contradiction
    | inr D => exact ⟨⟨B,D⟩,e,t⟩

abbrev leaf := part u (last main r u)
def ready : Ready r (leaf main r u) :=
  Classical.choose (exists_ready main r _ (settled main r u))

theorem ready_ok : ok main r (leaf main r u) (ready main r u) :=
  Classical.choose_spec (exists_ready main r _ (settled main r u))

abbrev D := (ready main r u).series
abbrev B := (ready main r u).small

def compact : Central.Compact u.M r :=
  ⟨⟨last main r u,(B main r u).val⟩,(B main r u).property⟩

theorem fixed : Settled (D main r u) := (ready_ok main r u).2

theorem origin (o : Origin u) : Origin (leaf main r u) :=
  Central.source (last main r u) o

variable {v : α → Leaf j} (h : reading Γ v)
include h

theorem projected :
    Recorded Γ (fun i => (v i).u) (fun i => last main r (v i)) :=
  scanProjection main r (ScanInput.fixed h)

theorem inputs : reading Γ (fun i => leaf main r (v i)) :=
  ⟨h.degree,h.scale,(Problem.read (fun i => (v i).toProblem) h.payload).1.put.append
    (projected main r h).child.write⟩

theorem series :
    ChiefScan.Survey Γ (M := fun i => (leaf main r (v i)).M)
      (fun i => (leaf main r (v i)).u) (fun i => D main r (v i)) :=
  survey (inputs main r h).data (fun i => (leaf main r (v i)).view)
    ChiefScan.refine (fun i => D main r (v i)) (fun i => fixed main r (v i))

theorem packet :
    Word Γ (fun i => packedRows (leaf main r (v i)).M.gens (B main r (v i)).val.map) := by
  apply (strip (Position.collect main r (ScanInput.fixed (inputs main r h)))).congr
  intro i
  change (Position.atExit (u := leaf main r (v i)) r (attempt main r (leaf main r (v i)))).drop 1 = _
  rw [(ready_ok main r (v i)).1]
  rfl

end Survey

end GI.LogSquared.CentralRAM
end
