module

public import Isomorphism.LogSquared.TerminalRAM.Scene
public import Isomorphism.First.Quartic.Ordinary.Order.Width
public import GIMachine.First.Atom.Number

@[expose] public section

/-! # Testing the exact stopping condition without materializing large indices -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide.Wire.Payload (Host)
open GI.LogSquared.Wide.VectorEntry.Carrier (atJob pairQuery)
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire.Payload.Motion (Leaf)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Frame.Quartic

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Position.Batches GI.Vector.Homogeneous.Relative
open GI.RAM.Quartic.Binary

variable {e : ℕ}

namespace Scene

variable (x : Scene e)

abbrev index := Enumerate.index x.N x.S.gens

theorem small : x.index ≤ x.size ^ 12 ↔ x.reps ≠ [] := by
  refine ⟨fun hi h => (Threshold.empty x.S.gens h).not_ge hi,fun h => ?_⟩
  obtain ⟨hl,hc⟩ := Threshold.complete x.S.gens h
  rw [index,Enumerate.index_eq]
  exact (Endgame.cover_bound _ _ hc).trans hl

def view : Atom.View where
  G := x.N.G
  X := _
  D := x.N.domain
  n := x.parent.n
  e := x.N.number
  order := Atom.View.number_order _ x.N.domain.nodup x.N.domain.covers

theorem acts : x.view.act = cover x.N := rfl

end Scene

theorem Input.small {x : α → Scene e} (h : Input Γ x)
    (bound : Num Γ (fun i => (x i).size ^ 12)) :
    Num Γ (fun i => bit ((x i).reps ≠ [])) := by
  let v := fun i => (x i).view
  let s := fun i => (x i).N.gens
  let b := fun i => (x i).S.gens
  have hn : Num Γ (fun i => (v i).n) := h.core.data.degree
  have hs := Engine.Order.binary_order v s hn h.core.data.columns.gens
  have hb := Engine.Order.binary_order v b hn h.lifts
  have sub : ∀ i, listGroup (b i) ≤ listGroup (s i) := by
    intro i
    rw [show listGroup (s i) = ⊤ from (x i).N.generated]
    exact le_top
  have test := Engine.Order.scaled v b s sub
    (GI.RAM.Quartic.Binary.mul (ofNum bound) hb) hs
  exact test.congr fun i => congrArg bit (propext (x i).small)

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd
end
