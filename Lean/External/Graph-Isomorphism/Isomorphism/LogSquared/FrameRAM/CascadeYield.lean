module

public import Isomorphism.LogSquared.FrameRAM.CascadeChild
public import Isomorphism.LogSquared.FrameRAM.CascadeVector

@[expose] public section

/-! # Dependent outputs with a trace and a certificate -/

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
universe u
variable {Y : α → Type u} {f : α → Policy} {put : ∀ i, Y i → Bits}
    {ok : ∀ i, Y i → List Ticket → Prop}

def Yield (Γ : Formula.Context α) (f : α → Policy) {Y : α → Type u}
    (put : ∀ i, Y i → Bits) (ok : ∀ i, Y i → List Ticket → Prop) : Prop :=
  ∃ (l : α → List Ticket) (y : ∀ i, Y i),
    Stage Γ (fun i => dialogue (f i) (l i)) (fun i => put i (y i)) ∧
    ∀ i, ok i (y i) (l i)

theorem immediate (y : ∀ i, Y i) (w : Word Γ (fun i => put i (y i))) (h : ∀ i, ok i (y i) []) :
    Yield Γ f put ok :=
  ⟨fun _ => [],y,done w,h⟩

theorem branch {P : α → Prop} [DecidablePred P] (hp : Num Γ (fun i => bit (P i)))
    (yes : Yield (Γ.reindex (@Subtype.val α P)) (fun i => f i.val)
      (fun i => put i.val) (fun i => ok i.val))
    (no : Yield (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (fun i => f i.val)
      (fun i => put i.val) (fun i => ok i.val)) : Yield Γ f put ok := by
  obtain ⟨a,y,w,h⟩ := yes
  obtain ⟨b,z,t,g⟩ := no
  let l := fun i => if e : P i then a ⟨i,e⟩ else b ⟨i,e⟩
  let v := fun i => if e : P i then y ⟨i,e⟩ else z ⟨i,e⟩
  refine ⟨l,v,split hp ?_ ?_,?_⟩
  · apply weaken w
    · exact fun i => by simp only [l,dite_eq_left i.property]
    exact fun i => by simp only [v,dite_eq_left i.property]
  · apply weaken t
    · exact fun i => by simp only [l,dite_eq_right i.property]
    exact fun i => by simp only [v,dite_eq_right i.property]
  intro i
  by_cases e : P i
  · simpa only [l,v,dite_eq_left e] using h ⟨i,e⟩
  simpa only [l,v,dite_eq_right e] using g ⟨i,e⟩

theorem follow {s : α → List Ticket} {w : α → Bits}
    (h : Stage Γ (fun i => dialogue (f i) (s i)) w)
    (k : Yield (Γ.adjoin w) f put (fun i y t => ok i y (s i ++ t))) : Yield Γ f put ok := by
  obtain ⟨t,y,v,g⟩ := k
  exact ⟨fun i => s i ++ t i,y,weaken (bind h v) (fun _ => List.map_append.symm)
    (fun _ => rfl),g⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
