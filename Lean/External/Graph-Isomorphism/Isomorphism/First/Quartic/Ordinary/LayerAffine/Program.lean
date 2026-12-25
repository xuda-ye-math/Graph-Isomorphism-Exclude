module

public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Interface
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Run

@[expose] public section

/-!
# Executing the ordinary abelian return

The source of every affine request is the actual ordered series of
the original frame. Only the leaf-plan implementation is supplied.
The pairing, interval searches, tape split and pair restoration all
run on the visible words.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary.Frame

theorem replay {k b : ℕ} {A : Solver k} {ha : Priced A b} (build : Build A ha) :
    Replay A ha := by
  intro α Γ x z f pre rem tail data scale work topDegree top lower upper hz valid short good
    split rest ht
  let s : α → Session A ha := fun i =>
    { x := x i
      z := singlePairs (x i).j (x i).hd (z i)
      h := ⟨f i,pre i,tail i⟩
      valid := valid i
      short := short i
      good := good i
      given := ⟨rem i,split i,rest i⟩ }
  have src : Source Γ x := ⟨data,scale,work,topDegree,top⟩
  have init : Word Γ (fun i => (s i).h.tapeAt 0) := by
    apply ht.congr
    intro i
    rw [History.tapeAt,List.drop_zero]
  have h := Session.iterate build s src lower upper (single (x := x) hz) init
  exact h.congr fun i => (s i).last (rem i) (split i)

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine
