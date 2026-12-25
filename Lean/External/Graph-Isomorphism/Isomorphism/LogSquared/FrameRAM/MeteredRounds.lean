module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyStage

@[expose] public section

/-! # Eight charged panel changes using a uniform traversal and primary reduction -/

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
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions Summand.Assembly

theorem Ends.pull {Q : α → Profile → Prop} (k : Ends Γ Q)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Ends Δ (Q ∘ e) := by
  refine ⟨fun i => k.narrow (e i),fun i => k.drop (e i),?_,?_⟩
  · intro γ Ω f j
    exact k.leaf (e := e ∘ f) ⟨j.port ∘ inc.port,fun z i =>
      (j.value (inc.port z) i).trans (inc.value z (f i))⟩
  intro γ Ω f j
  exact k.gap (e := e ∘ f) ⟨j.port ∘ inc.port,fun z i =>
    (j.value (inc.port z) i).trans (inc.value z (f i))⟩

variable {t W B b : α → ℕ}
    (main : CFSG) (c : CoverFacts) (facts : PolarFacts)
    (service : PrimaryService) (run : Traversal)
    (ht : Num Γ t) (lease : Num Γ b) (pay : ∀ i, 2^B i ≤ b i)
    (width : ∀ i, W i ≤ B i)
include main c facts service run ht lease pay width

theorem metered (k : ℕ) : ∀ j, j+k = 8 → 0 < k →
    ∀ r : α → ℕ, Num Γ r →
      Ends Γ (fun i => Meter (t i) (W i) (B i) j (r i)) := by
  induction k with
  | zero => intro j _ h; omega
  | succ k ih =>
    intro j total _ r hr
    refine ⟨fun _ _ _ => Meter.thin,fun _ _ _ => Meter.erase,?_,?_⟩
    · intro β Δ e inc a ok u pos low
      exact solvableLeaf (Γ := Δ) (a := a) (fun i => (ok i).solvable)
        (e := id) ⟨id,fun _ _ => rfl⟩ u pos low
    intro β Δ e inc a ok u _ _ gap
    refine Summand.Assembly.strict (j := j) (t := t ∘ e) (W := W ∘ e)
      (r := r ∘ e) (B := B ∘ e) main c facts service (ht.weaken inc)
      (hr.weaken inc) (lease.weaken inc) (fun i => pay (e i)) (fun i => width (e i))
      ?_ a ok u gap
    intro more γ Ω f sub v ready data cost
    have jinc : Inclusion Γ Ω (e ∘ f) :=
      ⟨sub.port ∘ inc.port,fun z i => (sub.value (inc.port z) i).trans (inc.value z (f i))⟩
    have later := ih (j+1) (by omega) (by omega) _ (nextRadius_num hr)
    exact run (later.pull jinc) v ready data
      (Budgeted.scales (fun i => (ready i).toBudgeted) (ht.weaken jinc)
        (lease.weaken jinc) (fun i => pay (e (f i)))) cost

end Node

end GI.LogSquared.FrameRAM
end
