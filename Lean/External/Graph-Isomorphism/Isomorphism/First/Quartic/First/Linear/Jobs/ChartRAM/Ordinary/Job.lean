module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ordinary.Inputs

@[expose] public section

/-!
# The ordinary branch of a chart on either route

The semantic job retains a proof that the chart layout is masked.
The presentation never queries this proof. Its two input words are
precisely the current test, including any saturation performed in a
previous step.
-/

noncomputable section


namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open Callback GI.Quartic.Large.Linear.Engine

namespace Setting

variable (x : Setting) (hd : 5 ≤ x.d) (mask : x.L.Masked) (z : Test x.H)

def job : FrameJob where
  d := x.d
  hd := hd
  measure := x.measure
  n := x.n
  s := x.s
  H := x.H
  Q := x.Q
  I := x.I
  C := x.C
  B := x.B
  gen := x.gen
  N := x.C.relations
  L := x.L
  mask := mask
  G := x.G
  K := x.K
  q := x.q
  π := x.π
  e := x.e
  cut := x.cut
  geometry := x.geometry
  gamma := x.gamma
  z := z

def OrdinaryAnswer (l : Script) (b : Option (GeneratorCoset x.H)) : Prop :=
  ∃ r, (x.job hd mask z).Answers l r ∧ b = x.C.packed r

end Setting

namespace Given

section
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]
variable {α β : Type} {Γ : Context α} {x : α → Setting} (h : Given Γ x)
include h

variable (hd : ∀ i, 5 ≤ (x i).d) (mask : ∀ i, (x i).L.Masked)
    (z : ∀ i, Test (x i).H)
    (left : Word Γ (fun i => coset (x i).H.subtype (z i).left))
    (right : Word Γ (fun i => coset (x i).H.subtype (z i).right))

include left right

theorem presentation : Presentation Γ (fun i => (x i).job (hd i) (mask i) (z i)) :=
  ⟨h.degree,h.work,h.data.measure,h.data.degree,h.data.topDegree,h.key,h.cover,h.top,
    h.roots,h.relations,left,right⟩

end

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]
variable {α β : Type} {Γ : Context α} {x : α → Setting} (h : Given Γ x)
include h

variable (hd : ∀ i, 5 ≤ (x i).d) (mask : ∀ i, (x i).L.Masked)
    (z : ∀ i, Test (x i).H)
    (left : Word Γ (fun i => coset (x i).H.subtype (z i).left))
    (right : Word Γ (fun i => coset (x i).H.subtype (z i).right))

include left right

theorem ordinary (W : Traversal) (l : α → Script) (b : ∀ i, Option (GeneratorCoset (x i).H))
    (ans : ∀ i, (x i).OrdinaryAnswer (hd i) (mask i) (z i) (l i) (b i)) :
    Plays Γ l (fun i => reply (x i).H.subtype (b i)) := by
  choose r solved hb using ans
  have hw := (h.presentation hd mask z left right).run W l r solved
  apply Plays.finish hw
  intro β e recv
  apply ((h.reindex e).packed (fun i => r (e i)) recv).congr
  intro i
  exact congrArg (reply (x (e i)).H.subtype) (hb (e i)).symm

end Given
end GI.Quartic.Large.Linear.Jobs.ChartRAM

