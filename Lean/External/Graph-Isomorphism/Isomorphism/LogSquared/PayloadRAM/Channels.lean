module

public import Isomorphism.LogSquared.PayloadRAM.Host

@[expose] public section

/-! # Uniform access to parent parameters and to charged table calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000

namespace Host
variable (h : Host e)
theorem honest (z : h.tree.Node) : VectorEntry.Honest (h.P.recall z) h.f :=
  ⟨h.valid,fun _ => h.good _⟩

theorem checks {Y : Type} (q : h.port.Program Y) : Checks h.f q :=
  fun i _ => h.valid i

structure Shown (Γ : Formula.Context α) (x : α → Host e) : Prop where
  degree : Num Γ (fun i => (x i).x.d)
  scale : Num Γ (fun i => (Scales.mk (x i).x.d).P)
  measure : Num Γ (fun i => (x i).x.j.measure)
  tables : Sweep.TablesPlay Γ (fun i => (x i).port)

variable {x : α → Host e} (q : Shown Γ x)
include q

theorem Shown.pull {f : β → α} (inc : Inclusion Γ Δ f) : Shown Δ (fun i => x (f i)) :=
  ⟨q.degree.weaken inc,q.scale.weaken inc,q.measure.weaken inc,
    Sweep.TablesPlay.pull (Γ := Γ) (x := fun i => (x i).port) q.tables f inc⟩

theorem Shown.reindex (f : β → α) : Shown (Γ.reindex f) (fun i => x (f i)) :=
  q.pull (f := f) ⟨id,fun _ _ => rfl⟩

theorem Shown.liftFin (n : α → ℕ) : Shown (Γ.bindFin n) (fun i => x i.1) :=
  q.pull (f := Sigma.fst) ⟨some,fun _ _ => rfl⟩
end Host

def Reads (R : Host e → Stack.Rule) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Host e), Host.Shown Γ x →
    ∀ (w : α → Bits) (l : α → Script) (y : α → Bits),
      (∀ i, R (x i) (w i) (l i) (y i)) → Word Γ w → Plays Γ l y

theorem Reads.uniform {R : Host e → Stack.Rule} (s : Reads R)
    {x : α → Host e} (q : Host.Shown Γ x) :
    Stack.Uniform Γ (fun i => R (x i)) := by
  intro β Δ g inc
  exact s _ (q.pull inc)

def combine (v c a : Host e → Stack.Rule) (x : Host e) : Code
  | .vector => v x
  | .chart => c x
  | .attachment => a x

theorem uniform {v c a : Host e → Stack.Rule} (hv : Reads v) (hc : Reads c) (ha : Reads a)
    {x : α → Host e} (q : Host.Shown Γ x) : Code.Uniform Γ (fun i => combine v c a (x i)) := by
  rintro (_|_|_)
  · exact hv.uniform q
  · exact hc.uniform q
  · exact ha.uniform q

end GI.LogSquared.Wide.Wire.Payload
end
