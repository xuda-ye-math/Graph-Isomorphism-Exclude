module

public import Isomorphism.LogSquared.ProjectionRAM.Fold
public import Isomorphism.LogSquared.StairRAM.Endpoint
public import Isomorphism.LogSquared.Feedback.Tape
public import Isomorphism.First.Quartic.Projection.Inflation.Plan.Build

@[expose] public section

/-! # Reading a packed one-position problem at the short scale -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
namespace One

structure Reads (Γ : Formula.Context α) (q : α → One j) : Prop where
  given : Engine.Given Γ (fun i => (q i).x) .logSquared
  bound : Num Γ (fun i => (q i).N)

theorem read (h : Word Γ (fun i => expanded (q i).x.d (q i).body)) : Reads Γ q := by
  obtain ⟨hp,hw⟩ := readNat (n := fun i => (Scales.mk (q i).x.d).P) (x := fun i => (q i).input) h
  obtain ⟨hd,hb⟩ := readNat (n := fun i => (q i).x.d) (x := fun i => (q i).body) hw
  obtain ⟨hn,hx⟩ := readNat (n := fun i => (q i).N) (x := fun i => (q i).x.j.payload.encode) hb
  exact ⟨Wire.Scan.given _ hd hx hp,hn⟩

theorem Reads.pull {β : Type} {Δ : Formula.Context β} {f : β → α}
    (h : Reads Γ q) (inc : Inclusion Γ Δ f) : Reads Δ (q ∘ f) :=
  ⟨h.given.pull f inc.1 inc.2,h.bound.pull f inc.1 inc.2⟩

theorem raw (j : ℕ) :
    Paid (One.N (j := j)) (fun q => q.x.d) (fun q => q.body.length) := by
  let n := Paid.input (One.N (j := j)) (fun q => q.x.d)
  apply ((n.add (Paid.const _ _ 1)).add n).mono
  intro q
  rw [body,header,List.length_append,Codec.nat_length]
  apply Nat.add_le_add_left
  exact (Nat.le_add_left _ 16).trans q.small

end One

end GI.LogSquared.ProjectionRAM
end
