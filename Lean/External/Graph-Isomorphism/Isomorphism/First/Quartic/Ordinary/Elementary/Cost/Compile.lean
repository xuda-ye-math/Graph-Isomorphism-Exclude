module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Pay

@[expose] public section

/-!
# Compiling the same routine for every admissible active call

The sample is semantic. The compiler sees the displayed degree,
the two scale fields and the input word. The event list remains
external to the machine and may have any label type.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Regular Regular.ElementaryControl Regular.Comparison
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Regular.ElementaryControl.Cost

open GI.Quartic.Large.Linear
open Regular.Layers
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

universe u v

variable {β : Type u} {sample : β → Layers.Source}

def PlaysOn (sample : β → Layers.Source) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → β),
    Num Γ (fun i => (sample (x i)).d) →
    Num Γ (fun i => (Scales.mk (sample (x i)).d).W) →
    Num Γ (fun i => Timing.work (sample (x i)).d) →
    Word Γ (fun i => (sample (x i)).v) →
    Plays Γ (fun i => (sample (x i)).log) (fun i => (sample (x i)).answer)

theorem PlaysOn.next (p : PlaysOn sample) :
    Layers.Source.NextWide (fun x => ∃ z, sample z = x) := by
  intro α Γ x pre rem hx split hd hs hw hv tape
  choose z hz using hx
  have he : sample ∘ z = x := funext hz
  subst x
  exact (p z hd hs hw hv).next pre rem split tape

theorem PlaysOn.compile (p : PlaysOn sample) (m : ℕ) (t : Raised.Plan) (layer : Routine) :
    ∃ r : Routine, ∀ z : β, ∀ {X : Type v} (l : List X) (ask reply : X → Bits),
      l.map (fun q => (ask q,reply q)) = (sample z).log →
      ∀ N, 1 ≤ N → (sample z).wideSize + layer.fee N ≤ price t layer N →
      ∀ w : Bits, w.length ≤ layer.fee N → ∃ n,
        Eval (schedule m (sample z).d ask reply) r.code
          (held (sample z).v w) (held (sample z).answer w) l n ∧ n ≤ r.fee N := by
  obtain ⟨A,b,hb⟩ := monomial (price_poly t layer)
  obtain ⟨r,run⟩ := Layers.Source.NextWide.compileBounded.{v}
    (ok := fun x => ∃ z, sample z = x) p.next m A b
  refine ⟨r,?_⟩
  intro z X l ask reply fitted N hn bound
  exact run (sample z) ⟨z,rfl⟩ l ask reply fitted N (layer.fee N) (bound.trans (hb N hn))

end Regular.ElementaryControl.Cost

end GI.Quartic.OrdinaryRAM
