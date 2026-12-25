module

public import Isomorphism.LogSquared.RelativeRAM.Table.Arena

@[expose] public section

/-! # Tail-first intersection replay including the empty list -/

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

theorem impose (env : Arena Γ x) (live : Meets Γ x) (c : ∀ i, List (x i).Value)
    (hn : Num Γ (fun i => (c i).length))
    (cell : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (c (e i)).length, Num Δ (fun i => (j i).val) →
      Word Δ (fun i => (x (e i)).reply ((c (e i)).get (j i)))) :
    Plays Γ (fun i => (x i).X.log ((x i).conjunction (c i)))
      (fun i => (x i).result ((x i).conjunction (c i))) := by
  let n := fun i => (c i).length
  let u := fun i k => (x i).result ((x i).suffix (c i) k)
  let p := fun i j => (x i).X.log ((x i).turn (c i) j)
  have start : Word Γ (fun i => u i 0) := by
    apply env.start.congr
    intro i
    dsimp only [u]
    rw [(x i).suffix_zero]
    rfl
  have step : Fold.Turn Γ n p u := by
    intro β Δ e inc j hj state
    let idx := fun i => (x (e i)).index (c (e i)) (j i)
    have value := cell inc idx ((hn.weaken inc).sub (hj.add (Num.const _ 1)))
    have run := live inc
      (fun i => (x (e i)).operand (c (e i)) (j i))
      (fun i => ((x (e i)).suffix (c (e i)) (j i).val).run (x (e i)).X.f)
      value state
    exact Plays.congr run (fun _ => rfl)
      (fun i => (x (e i)).suffix_value (c (e i)) (j i))
  have cap := Cap.fixed_power (env.degree.add (Num.const _ 2)) 7
  have run := Plays.fold (p := p) (u := u) start hn step cap
    (fun i j _ => (x i).compact (c i) j)
  apply Plays.congr run
  · intro i
    rw [Sweep.Port.log,events,(x i).conjunction_requests,List.flatMap_assoc]
    rfl
  · intro i
    dsimp only [u]
    rw [(x i).suffix_full]


end GI.LogSquared.Wide.Wire.RelativeRun
end
