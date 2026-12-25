module

public import Isomorphism.LogSquared.FrameRAM.CascadeAfter
public import Isomorphism.LogSquared.FrameRAM.CascadeYield

@[expose] public section

/-! # One adaptive transition for all encoded mathematical states -/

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
variable {J : α → Type} {Y : ∀ i, J i → Type u} {f : α → Policy}

def OnStates (Γ : Formula.Context α) (f : α → Policy)
    (x y : ∀ i, J i → Bits) (put : ∀ i (q : J i), Y i q → Bits)
    (s : ∀ i, J i → List Ticket) (v : ∀ i (q : J i), Y i q) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ q : ∀ i, J (e i), Word Δ (fun i => x (e i) (q i)) →
      Word Δ (fun i => y (e i) (q i)) →
      Plays Δ (fun i => dialogue (f (e i)) (s (e i) (q i)))
        (fun i => put (e i) (q i) (v (e i) (q i)))

theorem select (x y : ∀ i, J i → Bits) (put : ∀ i (q : J i), Y i q → Bits)
    (ok : ∀ i (q : J i), Y i q → List Ticket → Prop)
    (work : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ q : ∀ i, J (e i), Word Δ (fun i => x (e i) (q i)) → Word Δ (fun i => y (e i) (q i)) →
        Yield Δ (f ∘ e) (Y := fun i => Y (e i) (q i)) (fun i => put (e i) (q i))
          (fun i => ok (e i) (q i))) :
    ∃ (s : ∀ i, J i → List Ticket) (v : ∀ i (q : J i), Y i q),
      OnStates Γ f x y put s v ∧ ∀ i q, ok i q (v i q) (s i q) := by
  let g := @Sigma.fst α J
  let X := fun i : Σ i, J i => x i.1 i.2
  let Z := fun i : Σ i, J i => y i.1 i.2
  let E := ((Γ.reindex g).adjoin X).adjoin Z
  have j : Inclusion Γ E g := ⟨fun k => some (some k),fun _ _ => rfl⟩
  obtain ⟨s,v,h,w⟩ := work j Sigma.snd (Word.input E (some none)) (Word.input E none)
  refine ⟨fun i q => s ⟨i,q⟩,fun i q => v ⟨i,q⟩,?_,fun i q => w ⟨i,q⟩⟩
  intro β Δ e inc q a d
  let F := fun i => Sigma.mk (e i) (q i)
  let U := Δ.adjoin (X ∘ F)
  have z : Inclusion E (U.adjoin (Z ∘ F)) F := by
    refine ⟨Option.map (Option.map inc.port),?_⟩
    rintro (_ | (_ | k)) i
    · rfl
    · rfl
    exact inc.value k i
  have b : Stage (U.adjoin (Z ∘ F)) ((fun i => dialogue ((f ∘ g) i) (s i)) ∘ F)
      ((fun i => put (g i) i.2 (v i)) ∘ F) := Stage.pull h z
  have c : Word U (Z ∘ F) := d.pull id some (fun _ _ => rfl)
  exact unbind (extend c b) (Δ := Δ) (g := id) ⟨id,fun _ _ => rfl⟩ a
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
