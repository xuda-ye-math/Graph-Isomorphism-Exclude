module

public import Isomorphism.LogSquared.RelativeRAM.Power.Diagonal

@[expose] public section

/-! # Returning a compressed diagonal answer for arbitrary valid packet responses -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.RAM.QuarticProjection.Listed.Anchor (local_table)
namespace Crossing
variable (a : Crossing)

abbrev zero : Fin a.q := ⟨0,a.positive⟩
abbrev result := shrink a.x.D.base
  ((a.read.map (Diagonal.recover a.zero)).map (Shared.project a.zero))

end Crossing

namespace Ready
variable {a : α → Crossing} (t : Ready Γ a)
include t

theorem project (h : Word Γ (fun i => (a i).response)) :
    Word Γ (fun i => (a i).x.reply (a i).result) := by
  let R := fun i => (a i).x.D.base
  let v := fun i => (a i).action
  let b := fun i => (a i).read
  let j := fun i => (a i).zero
  let c := fun i => (b i).getD ⟨[],1⟩
  have w := Pullback.content v b t.cost h
  obtain ⟨hs,hr⟩ := Pullback.parts v c t.cost w
  have list := diagonal_list (a := a) (fun i => (c i).generators) j t.coord.size t.count hs
  have rep := local_table R (fun i => (c i).rep) j t.count t.coord.size (Num.const Γ 0) hr
  let out := fun i => ((b i).map (Diagonal.recover (j i))).map (Shared.project (j i))
  apply GI.Quartic.TableRAM.shrinkWord R out t.coord.size
  apply (h.iteTop ((Word.bit Γ true).append (Word.append list rep)) (Word.bit Γ false)).congr
  intro i
  unfold Crossing.response
  dsimp only [out,c,b]
  cases (a i).read <;> rfl

theorem finish : Plays Γ (fun i => (a i).x.X.script (a i).call)
    (fun i => (a i).x.reply (a i).result) := by
  apply t.play.finish
  intro β e h
  exact (t.pull (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩).project h

end Ready

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
