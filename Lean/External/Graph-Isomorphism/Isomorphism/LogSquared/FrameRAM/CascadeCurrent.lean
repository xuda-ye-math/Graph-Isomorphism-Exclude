module

public import Isomorphism.LogSquared.FrameRAM.CascadeBoard

@[expose] public section

/-! # Restriction to the current coset preserves the root-relative ledger -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Support
variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ} {f : α → Policy}

theorem Prepared.scale (u : Prepared Γ r a j p) : Scale Γ a :=
  u.root.scale.transport (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => (j i).limits)

theorem Prepared.current (u : Prepared Γ r a j p) (c : ∀ i, GeneratorCoset (a i).H)
    (hc : Word Γ (fun i => (a i).output (some (c i)))) :
    Prepared Γ r (fun i => (a i).current (c i)) (fun i => (j i).current (c i))
      (fun i => (p i).current (c i)) := by
  let v := fun i => (a i).current (c i)
  let t := fun i => (j i).current (c i)
  let q := fun i => (p i).current (c i)
  have idx : Trail.Indexed Γ (fun i => (r i).L) t := ⟨u.root.base,u.indexed.mask⟩
  have ok : ∀ i, (t i).Aligned (r i).L.model (q i) := fun i => (u.fits i).aligned
  obtain ⟨s,w⟩ := Solvable.parts (fun i => (a i).act) (fun i => some (c i))
    u.localBase.entry.degree hc
  have d : Data Γ v := u.localBase.entry.toData.onCurrent c w s
  refine ⟨u.root,idx,idx.restricted (p := q) ok d,u.ring,?_,u.pos⟩
  intro i
  have z := (u.fits i).bounded
  have h := u.root.narrow i _ _ (u.fits i).ok ((a i).currentProfile (c i))
  exact ⟨ok i,⟨z.floor,z.labels,z.prime,z.height,z.coeff⟩,h,(u.fits i).history.restrict (c i)⟩

def Paid (r : Root) (s : List Ticket) (price : ℕ) : Prop :=
  (∀ t ∈ s, Valid r t) ∧ debit s ≤ price

def charge (v : Node) (B : Finset v.v.P.I) (ds : List ℕ) :=
  (ds.map (fun n => (v.v.P.without B).reserve n 0)).sum

abbrev order (r : Root) (a : Node) (j : Trail r.a a) := j.rows r.L
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
