module

public import Isomorphism.LogSquared.JointRAM.Channel

@[expose] public section

/-! # Computing both actions at each wreath coordinate -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.JointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Sent
variable {a : α → Channel} (t : Sent Γ a)
include t

theorem transfer {m : α → ℕ} (f : ∀ i, (a i).G →* Perm (m i)) (hm : Num Γ m)
    (hf : PermList Γ (fun i => (a i).R.gens.map (f i)))
    (g : ∀ i, (a i).G) (hg : Scan.Table Γ (fun i => (a i).R.action (g i))) :
    Scan.Table Γ (fun i => f i (g i)) := by
  have p := Atom.Lift.transfer (fun i => (a i).R.action) f (fun i => (a i).R.injective)
    (fun i => (a i).R.gens) (fun i => [g i]) (fun i => (a i).R.generated)
    t.size hm t.gens hf ((Num.const Γ 1).put.append (Word.append hg (Word.const Γ [])))
  exact p.get hm (i := fun _ => ⟨0,Nat.lt_succ_self 0⟩) (Num.const Γ 0)

theorem pair (g : ∀ i, (a i).w.Source)
    (hg : Scan.Table Γ (fun i => Blocks.number (a i).R (a i).w.q (g i))) :
    Scan.Table Γ (fun i => (a i).joint (g i)) := by
  let n := fun i => (a i).w.q
  have rows := GI.Quartic.TableRAM.rows (fun i => (a i).R) g t.size t.count hg
  have b := t.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  let y := fun j : Σ i, Fin (n i) => (g j.1).base j.2
  have p := b.transfer (fun j => (a j.1).S.top) b.split.topSize b.split.top y rows.base
  have l := b.transfer (fun j => (a j.1).S.localAction) b.split.localSize b.split.small y rows.base
  exact t.shape.pair (z := fun i => (a i).θ (g i)) ⟨rows.outer,p⟩ ⟨rows.outer,l⟩

theorem coset (c : ∀ i, GeneratorCoset (a i).w.Source)
    (hc : Word Γ (fun i => (a i).input (c i))) :
    Word Γ (fun i => Pullback.coset (a i).joint (c i)) :=
  map_coset (fun i => Blocks.number (a i).R (a i).w.q) (fun i => (a i).joint) c t.cost
    (fun {_ _ _} inc => (t.pull inc).pair) hc

end Sent

end GI.LogSquared.Wide.Wire.JointPlay
end
