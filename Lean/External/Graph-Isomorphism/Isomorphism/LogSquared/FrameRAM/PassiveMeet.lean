module

public import Isomorphism.LogSquared.FrameRAM.PassivePrepared

@[expose] public section

/-! # Retain subgroup intersections in the reused permutation numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace Profile.Layout

variable {r W u : α → ℕ} {x : ∀ i, (a i).profile.Record (r i) (W i) (u i)}
    (p : ∀ i, Profile.Layout (x i)) (m : ∀ i, (a i).Model)
    (hr : ∀ i, 0 < r i) (h : ∀ i, (a i).Unmarked)

theorem intersections {f : ∀ i, (a i).Meets} (d : Intersections Γ (a := a) f) :
    Intersections Γ (a := nodes p m hr h) f := by
  intro β Δ e inc J group u hu
  have eq : (fun i => (nodes p m hr h (e i)).act.comp (u i)) =
      (fun i => (a (e i)).act.comp (u i)) :=
    funext fun i => MonoidHom.ext fun g =>
      reuse (p (e i)) (m (e i)) (hr (e i)) (h (e i)) (u i g)
  rw [eq]
  exact d inc u hu

variable {v : Node} {r₀ W₀ u₀ : ℕ} {z : v.profile.Record r₀ W₀ u₀}
    (l : Profile.Layout z) (k : 0 < r₀) (t : v.Unmarked)
    {q : v.Model} (R : Model.Room q)

def fullRoom (cover : ∀ x, includeAt l k t x ∈ R.host) :
    Model.Room (chart l q k t).model where
  host := ⊤
  contains _ := Subgroup.mem_top _
  closed _ _ _ := Subgroup.mem_top _
  solve f hf _ := R.solve ((includeAt l k t).comp f)
    ((injective l k t).comp hf) (fun g => cover (f g))

theorem ready {R : ∀ i, Model.Room (m i)} (d : Model.Ready Γ (p := m) R)
    (cover : ∀ i x, includeAt (p i) (hr i) (h i) x ∈ (R i).host) :
    Model.Ready Γ (a := nodes p m hr h) (p := fun i => (charts p m hr h i).model)
      (fun i => fullRoom (p i) (hr i) (h i) (R i) (cover i)) := by
  intro β Δ e inc J group f hf _
  exact d inc (fun i => (includeAt (p (e i)) (hr (e i)) (h (e i))).comp (f i))
    (fun i => (injective (p (e i)) (hr (e i)) (h (e i))).comp (hf i)) (fun i g => cover (e i) (f i g))

end Profile.Layout

end Node

end GI.LogSquared.FrameRAM
end
