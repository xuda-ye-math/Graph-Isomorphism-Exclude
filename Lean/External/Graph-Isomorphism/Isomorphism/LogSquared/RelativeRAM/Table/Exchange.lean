module

public import Isomorphism.LogSquared.RelativeRAM.Table.Back

@[expose] public section

/-! # Replaying the actual single exchange and restoring its compressed output -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}
open GI.RAM.ShortRead
variable (a b : ∀ i, (x i).Coset)

structure Physical (Γ : Formula.Context α) (X : α → Sweep.Port) : Prop where
  measure : Num Γ (fun i => (X i).j.measure)
  valid : ∀ i q, Wide.valid q ((X i).f q)
  exchange : ∀ i q, (X i).script q =
    [(false :: ShortRead.Second.question (X i).j.measure q.val.val,q.val.val.wireReply ((X i).f q))]

theorem Physical.pull {X : α → Sweep.Port} (u : Physical Γ X)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Physical Δ (fun i => X (e i)) :=
  ⟨u.measure.weaken inc,fun i => u.valid (e i),fun i => u.exchange (e i)⟩

theorem Coordinates.occupied (h : Coordinates Γ x) (u : Physical Γ (fun i => (x i).X)) :
    Occupied Γ x := by
  intro β Δ e inc a b ha hb
  let X := fun i => x (e i)
  let z := fun i => (X i).request (a i) (b i)
  let r := fun i => (X i).X.f (z i)
  have c := h.pull inc
  have q := (Word.bit Δ false).append ((u.measure.weaken inc).put.append (c.write a b ha hb))
  have p := Plays.ask q (fun i => (z i).val.val.wireReply (r i))
  apply Plays.congr (p.finish (v := fun i => (X i).reply ((X i).back (a i) (b i) (r i))) ?_)
    (fun i => (u.exchange (e i) (z i)).symm) (fun _ => rfl)
  intro γ g hr
  exact (c.pull (Δ := Δ.reindex g) (e := g) ⟨id,fun _ _ => rfl⟩).read
    (fun i => a (g i)) (fun i => b (g i)) (ha.reindex g) (fun i => r (g i)) hr

theorem Coordinates.meets (h : Coordinates Γ x) (u : Physical Γ (fun i => (x i).X)) :
    Meets Γ x :=
  Occupied.meets (x := x) (Γ := Γ) (h.occupied u) u.valid

end GI.LogSquared.Wide.Wire.RelativeRun
end
