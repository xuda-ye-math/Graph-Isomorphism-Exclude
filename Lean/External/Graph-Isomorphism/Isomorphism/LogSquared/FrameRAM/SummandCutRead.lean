module

public import Isomorphism.LogSquared.FrameRAM.SummandCut

@[expose] public section

/-! # A readable inventory with one common bound for every simple table -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.RadicalFree GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Division
structure Read (Γ : Formula.Context α) (main : CFSG) (s : α → Division) : Prop where
  inputs : Inputs Γ main (fun i => (s i).plan)
  radius : Num Γ (fun i => (s i).v.z.r)
  lease : ∃ n, Num Γ n ∧ ∀ i, 2^((s i).v.z.r^2) ≤ n i

variable {s : α → Division}

theorem prepare (main : CFSG) (eqp : Equipped Γ (fun i => (s i).v))
    (hr : Num Γ (fun i => (s i).v.z.r)) (pos : ∀ i, 0 < (s i).v.z.r)
    {n : α → ℕ} (hn : Num Γ n) (enough : ∀ i, 2^((s i).v.z.r^2) ≤ n i) :
    Read Γ main s := by
  obtain ⟨l,ys,p,R,D,a,_,_,_,b,_⟩ := eqp
  exact ⟨Layer.ready main b a.toData pos hn enough (fun i => (s i).hs)
    (fun i => (s i).gap) (fun i => (s i).P),hr,_,hn,enough⟩

namespace Read
variable {main : CFSG} (h : Read Γ main s)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Read Δ main (fun i => s (e i)) := by
  let _ := Clock.short main
  obtain ⟨n,hn,hb⟩ := h.lease
  exact ⟨Socle.Input.pull h.inputs e inc.port inc.value,h.radius.weaken inc,
    n ∘ e,hn.weaken inc,fun i => hb (e i)⟩

theorem lift (n : α → ℕ) : Read (Γ.bindFin n) main (fun z => s z.1) :=
  h.pull ⟨some,fun _ _ => rfl⟩

theorem degree : Num Γ (fun i => (s i).v.degree) := by
  let _ := Clock.short main
  exact h.inputs.degree

theorem count : Num Γ (fun i => (s i).sites.rows.length) :=
  (Inputs.length h.inputs).congr fun i => (s i).plan.count.symm

theorem access (j : ∀ i, Index (s i).P)
    (hj : Num Γ (fun i => Roster.rank (s i).sites (j i))) :
    Access Γ (fun i => (s i).plan) j := by
  obtain ⟨n,hn,hb⟩ := h.lease
  exact Inputs.access h.inputs hn j hj fun i => ((s i).small _).trans (hb i)

end Read
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
