module

public import Isomorphism.LogSquared.LinkRAM.Linked

@[expose] public section

/-! # The leaf policy fixes both terminal answers and their empty scripts -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Job.Link

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Tasks GI.Bound
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM (AuxWire)
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM
open GI.Faithful.Ordinary.Frame
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open Bilateral Equations

variable {k : ℕ}

abbrev Solver (k : ℕ) := ∀ d, GI.LogSquared.Affine.Irreducible d k

abbrev Residual (k : ℕ) := ∀ (u : StageInput) (q : Item u.F u.hd),
  Equations.Request q k → q.Reply → Script → Prop

variable (d : ℕ) (A : Solver k) (R : Residual k) (u : StageInput)
    (q : Item u.F u.hd)

def policy : AffineSpec := fun v p a s =>
  letI : Decidable (Fits p k) := by unfold Equations.Fits; infer_instance
  v.d = d ∧
    if hs : Fits p k then a = (Equations.small p (A v.d) hs).1.answer ∧ s = []
    else match (screen p).out with
    | .inl z => a = z.answer ∧ s = []
    | .inr z => R v p (Equations.request p ⟨hs,z.2.down⟩ z.1) a s

theorem compact (hd : u.d = d) (hs : Fits q k) :
    policy d A R u q (Equations.small q (A u.d) hs).1.answer [] := by
  unfold policy
  exact ⟨hd,by rw [dite_eq_left hs]; exact ⟨rfl,rfl⟩⟩

theorem stopped (hd : u.d = d) (hl : ¬ Fits q k) (a)
    (ha : (screen q).out = .inl a) : policy d A R u q a.answer [] := by
  unfold policy
  refine ⟨hd,?_⟩
  rw [dite_eq_right hl,ha]
  exact ⟨rfl,rfl⟩

theorem resume (hd : u.d = d) (hl : ¬ Fits q k) (t)
    (ht : (screen q).out = .inr t) (a s)
    (h : R u q (Equations.request q ⟨hl,t.2.down⟩ t.1) a s) :
    policy d A R u q a s := by
  unfold policy
  refine ⟨hd,?_⟩
  rw [dite_eq_right hl,ht]
  exact h

end GI.LogSquared.Wide.Wire.Job.Link
end
