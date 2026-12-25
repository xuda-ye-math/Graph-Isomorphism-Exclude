module

public import Isomorphism.LogSquared.FrameRAM.PassiveNarrow
public import Isomorphism.LogSquared.FrameRAM.ProfileTurn
public import Isomorphism.LogSquared.FrameRAM.SweepInduction

@[expose] public section

/-! # Use the same two boundary conditions throughout a tree following a change of product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open Profile.Layout DualAxis
variable {r W u : α → ℕ}

open GI.LogSquared.Models

def InLevel (r W u : ℕ) (s : Profile) :=
  s.z.t = DualAxis.threshold ∧ s.Single r W u

theorem InLevel.thin {s t : Profile} {r W u : ℕ} (h : InLevel r W u s)
    (e : s.Restricts t) : InLevel r W u t := by
  refine ⟨?_,e.single h.2⟩
  obtain ⟨J,_,rfl⟩ := e
  exact h.1

theorem InLevel.erase {s t : Profile} {r W u : ℕ} (h : InLevel r W u s)
    (e : s.Deletes t) : InLevel r W u t :=
  ⟨(congrArg Limits.t e.limits).trans h.1,e.single h.2⟩

def ChangeService (Γ : Formula.Context α) (r W u : α → ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ v : β → Node, Equipped Δ v →
      (∀ i, InLevel (r (e i)) (W (e i)) (u (e i)) (v i).profile) →
      (∀ i, 0 < (v i).v.d) → (∀ i, (v i).z.M < (v i).v.active) →
      (∀ i, (v i).StrictInput) →
      (∀ i, ∃ a : (v i).profile.Record (r (e i)) (W (e i)) (u (e i)),
        Nonempty (Profile.Layout a) ∧ Nonempty a.Z ∧ Subsingleton a.Z ∧
        Nonempty ((v i).Turn a)) → Solved Δ v

theorem boundaries (main : CFSG) (cover : CoverFacts) (large : ∀ i, highThreshold ≤ r i)
    (final : SmallService Γ r W u) (change : ChangeService Γ r W u) :
    Ends Γ (fun i => InLevel (r i) (W i) (u i)) := by
  refine ⟨fun _ _ _ => InLevel.thin,fun _ _ _ => InLevel.erase,?_,?_⟩
  · intro β Δ e inc v ok h _ small
    exact final.leaf (fun i => large_positive (large i)) inc v (fun i => (ok i).2) h small
  intro β Δ e inc v ok h hp big gap
  apply change inc v h ok hp big gap
  intro i
  obtain ⟨a,p,z,y⟩ := (ok i).2
  exact ⟨a,p,z,y,(v i).turn a main cover (large _) (ok i).1.ge (gap i)⟩

end Node

end GI.LogSquared.FrameRAM
end
