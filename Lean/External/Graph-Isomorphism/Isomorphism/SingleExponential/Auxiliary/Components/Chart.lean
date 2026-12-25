module

public import Isomorphism.SingleExponential.Auxiliary.Components.GridRAM
public import Isomorphism.SingleExponential.Auxiliary.Components.LoneRAM
public import Isomorphism.SingleExponential.Auxiliary.Components.Align

@[expose] public section

/-!
# A displayed orbit provides every movement request

A chart stores the projected addresses and the additional action.
The original label permutations come directly from the frame. No
per-pair witness or stabilizer list is included in the chart.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive First.Quartic.Inflation Affine.Mixed GI.Position.BudgetTest
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

section

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable [∀ i, Finite (W i)] [∀ i, DecidableEq (W i)]

structure Chart (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (o : ∀ i, (q i).Orbit) : Prop where
  rows : Num Γ (fun i => (o i).count)
  action : PermList Γ (fun i => (q i).gens.map (o i).action.toPerm)
  atRow : ∀ {β : Type} {Δ : Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ j : ∀ i, (o (g i)).Index, Num Δ (fun i => (j i).val) →
      Marked Δ (fun i => q (g i)) (fun i => (o (g i)).addr (j i))

variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable {o : ∀ i, (q i).Orbit}

namespace Chart

variable (h : Chart Γ q o)
include h

theorem weaken {g : β → α} (j : Inclusion Γ Δ g) :
    Chart Δ (fun i => q (g i)) (fun i => o (g i)) where
  rows := h.rows.weaken j
  action := Word.weaken h.action j
  atRow k := h.atRow (g := g ∘ _) ⟨k.port ∘ j.port,fun t i =>
    (k.value (j.port t) i).trans (j.value t _)⟩

theorem reindex (g : β → α) :
    Chart (Γ.reindex g) (fun i => q (g i)) (fun i => o (g i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem point (j : ∀ i, (o i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Marked Γ q (fun i => (o i).addr (j i)) :=
  h.atRow (g := id) ⟨id,fun _ _ => rfl⟩ j hj

end Chart

end

variable {α : Type} {Γ : Context α} {w : α → Site} {c : ℕ} {f : entries.Steps c}

theorem Part.presented (a : ∀ i, Part (w i))
    (v : Visible (entries.encoding f) Γ (fun i => entries.ordinary (w i).j (w i).x))
    (h : View Γ (fun i => (a i).q)) : Presented Γ (fun i => (a i).q) := by
  refine ⟨h,v.degree,?_⟩
  apply Word.congr v.generators
  intro i
  let u := action (w i).j.charged
  change (Codec.permutation _).list.put ((w i).x.l.map u) = _
  rw [← (w i).x.local_map,List.map_map]
  rfl

theorem Round.ready (a : ∀ i, Round (w i))
    (h : Presented Γ (fun i => (a i).q))
    (l : Chart Γ (fun i => (a i).q) (fun i => (a i).o)) : Ready Γ a where
  rows := l.rows
  labels := h.labels
  action := l.action
  atPair := by
    intro β Δ e g j k hj hk
    exact (h.weaken g).cell (fun i => (a (e i)).o) (l.rows.weaken g)
      (Word.weaken l.action g) j k hj hk (fun i => (a (e i)).hf)
      (l.atRow g j hj) (l.atRow g k hk)

theorem Lone.read (a : ∀ i, Lone (w i))
    (h : Presented Γ (fun i => (a i).q))
    (l : Chart Γ (fun i => (a i).q) (fun i => (a i).o)) :
    Read Γ (fun i => (a i).e) :=
  h.single (fun i => (a i).o) (fun i => (a i).index) (fun i => (a i).hf)
    (fun i => (a i).hs) (l.point (fun i => (a i).index) (Num.const Γ 0))

end GI.RAM.Auxiliary.SingleExponential.Components
