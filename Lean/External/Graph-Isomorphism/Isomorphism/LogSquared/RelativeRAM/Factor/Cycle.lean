module

public import GIMachine.First.Affine.Single.Marks.Query
public import Isomorphism.LogSquared.RelativeRAM.Factor.Lifting

@[expose] public section

/-! # One lifted three-cycle suffices for each support query -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.RAM.First.Affine.Single
open GI.Tables.Label.Decode

theorem cycle_table {n : α → ℕ} (a b d : ∀ i, Fin (n i)) (hn : Num Γ n)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (hd : Num Γ (fun i => (d i).val)) :
    Scan.Table Γ (fun i => (Marks.cycle (a i) (b i) (d i)).val) := by
  have left := Direct.Mask.swap (x := a) (y := b) hn ha hb
  have right := Direct.Mask.swap (x := a) (y := d) hn ha hd
  apply (Word.iteEq (Marks.distinct_num a b d ha hb hd) (Num.const _ 1)
    (left.mul right hn) (Scan.Table.identity hn)).congr
  intro i
  simp only [Marks.cycle,bit_eq]
  split <;> rfl

namespace Work
variable (z : Problem) (t : Request z)

namespace Chart
variable (c : Chart z t)

abbrev factor := (seed z t).letters c.large c.e
abbrev support := (part z t).M (c.factor z t).coordinates
abbrev fix (k : (seed z t).Index) (g : (seed z t).K) :=
  t.source.toPerm ((part z t).move ((seed z t).pos k) g.val).val
    (part z t).row = (part z t).row

theorem member (k : (seed z t).Index) (a : Alt c.m) :
    a ∈ Label.Marks.piece (c.support z t) k ↔
      fix z t k (c.lift z t a) := by
  have h := Direct.Mask.fixes (seed z t) c.large c.e k (c.lift z t a)
  have e : c.e ((part z t).project.subgroupMap (seed z t).K (c.lift z t a)) = a :=
    c.section_eq z t a
  rw [e] at h
  exact h

end Chart
end Work

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
