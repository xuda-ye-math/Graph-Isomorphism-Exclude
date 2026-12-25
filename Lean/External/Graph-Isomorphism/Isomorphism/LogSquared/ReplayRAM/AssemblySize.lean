module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyPhase
public import Isomorphism.LogSquared.ReplayRAM.SpliceList
public import Isomorphism.First.Quartic.Large.Second.Lengths

@[expose] public section

/-! # A readable size bound for restored rows and the first-cut response -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses WholeJob Site Phase)
namespace Assembly

variable {c : Rules} {w e : ℕ} (S : Assembly c w e)
open GI.RAM.First.Image
open GI.Quartic.Large.Whole

variable {α : Type} {Γ : Formula.Context α} {v : α → Visit}
    {j : ∀ i, Mid c w e (v i)}

theorem readExtent (hn : Num Γ (fun i => (v i).size)) :
    Num Γ (fun i => S.extent (v i)) := by
  let z := Num.const Γ 2
  have a := Cap.fixed_power (hn.add z) S.u
  exact a.add (Cap.fixed_power (a.add z) 5)

theorem readBound (hp : Num Γ (fun i => scale (v i).d))
    (hn : Num Γ (fun i => (v i).size)) :
    Num Γ (fun i => S.bound (v i)) := by
  apply ((Cap.fixed_power hp (Exact.box c).param).mul
    (Cap.fixed_power ((S.readExtent hn).add (Num.const Γ 2)) (Exact.box c).size)).congr
  exact fun _ => (LogSquaredBudget.scale _ _ _ _).symm

theorem readWires {n : α → ℕ} (a : Num Γ n) : Num Γ (fun i => wires (n i)) := by
  let one := Num.const Γ 1
  have p := Cap.fixed_power a 3
  have q := Cap.fixed_power a 8
  have r := (p.add one).add (p.mul (p.add one))
  exact one.add (((q.add one).add (q.mul r)).add r)

def room (x : Visit) := S.extent x + (2*S.bound x+2) + wires (S.bound x)

theorem readRoom (hp : Num Γ (fun i => scale (v i).d))
    (hn : Num Γ (fun i => (v i).size)) :
    Num Γ (fun i => S.room (v i)) := by
  have a := S.readBound hp hn
  let z := Num.const Γ 2
  exact ((S.readExtent hn).add ((z.mul a).add z)).add (readWires a)

def middle (x : Visit) (p : Mid c w e x) :=
  (p.val.payload.encode,p.val.encodeReply (S.result x p))

theorem middle_size (x : Visit) (h : S.source.Active x) (p : Mid c w e x)
    (mem : p ∈ S.mids x h) : (S.middle x p).1.length+1 ≤ S.extent x ∧
    (S.middle x p).2.length ≤ S.extent x := by
  constructor
  · have a := S.measured x h p mem
    change x.d + (16 + (S.middle x p).1.length) ≤ _ at a
    omega
  have k := (S.compact x h p mem).1
  exact (p.val.reply_size _ (Wide.Wire.correct S.family S.proj S.f e S.good _ _ _)).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right (by omega : p.val.degree ≤ (x.size+2)^S.u) 2)
      5).trans (Nat.le_add_left _ _))

end Assembly

end GI.LogSquared.Replay
end
