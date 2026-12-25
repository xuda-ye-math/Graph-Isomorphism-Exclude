module

public import Isomorphism.LogSquared.FrameRAM.PassiveTree

@[expose] public section

/-! # Locate each active regular permutation block inside a larger faithful domain -/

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
variable {v : Node} {m : v.Model}

/-- Extra points are permitted, including the entire passive action and
fixed points from earlier deletions. -/
structure Ports (m : v.Model) where
  atSite : (Σ j, v.v.P.T j) ↪ Fin v.degree
  move : ∀ (g : v.Universe) j (x : v.v.P.T j),
    m.perm g (atSite ⟨j,x⟩) = atSite ⟨j,x * (g.1 j)⁻¹⟩
  away : ∀ y, y ∉ Set.range atSite → ∀ g h : v.Universe, g.2 = h.2 → m.perm g y = m.perm h y

namespace Ports
variable (d : Ports m)

def owns (j : v.v.P.I) (y : Fin v.degree) := ∃ x, d.atSite ⟨j,x⟩ = y

theorem single (j k : v.v.P.I) (x : v.v.P.T k) :
    d.owns j (d.atSite ⟨k,x⟩) ↔ j = k := by
  constructor
  · rintro ⟨y,hy⟩
    exact congrArg Sigma.fst (d.atSite.injective hy)
  rintro rfl
  exact ⟨x,rfl⟩

theorem fixed (g : v.H) (j : v.v.P.I) :
    v.quiet g j ↔ ∀ y, d.owns j y → v.act g y = y := by
  change (v.v.q.incl g).1 j = 1 ↔ _
  rw [← m.agrees]
  constructor
  · rintro e _ ⟨x,rfl⟩
    rw [d.move,e,inv_one,mul_one]
  intro h
  have e := h (d.atSite ⟨j,1⟩) ⟨1,rfl⟩
  rw [d.move,one_mul] at e
  simpa using d.atSite.injective e

def marked (B : Finset v.v.P.I) (y : Fin v.degree) := ∃ j ∈ B, d.owns j y

theorem clip (B : Finset v.v.P.I) (g : v.Universe) (y : Fin v.degree) :
    m.cropped B g y = if d.marked B y then y else m.perm g y := by
  by_cases hy : y ∈ Set.range d.atSite
  · obtain ⟨⟨j,x⟩,rfl⟩ := hy
    have he : d.marked B (d.atSite ⟨j,x⟩) ↔ j ∈ B := by simp [marked,d.single]
    unfold Model.cropped
    rw [d.move,d.move]
    by_cases hj : j ∈ B <;> simp [he,hj,Model.clip]
  have no : ¬ d.marked B y := fun ⟨j,_,x,hx⟩ => hy ⟨⟨j,x⟩,hx⟩
  rw [ite_eq_right no]
  exact d.away y hy _ _ rfl

end Ports
end Node

end GI.LogSquared.FrameRAM
end
