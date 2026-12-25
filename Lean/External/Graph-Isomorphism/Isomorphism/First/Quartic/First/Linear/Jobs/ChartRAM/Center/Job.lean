module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Enter
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Key

@[expose] public section

/-!
# The single mixed reentry of a doubled chart

The underlying ordinary presentation is built on the doubled
permutation domain. Projection of its returned coset to a pair of
group elements preserves the bytes of every table.
-/

noncomputable section


namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Abelian.Preliminary.Centers

namespace Twin

variable (t : Twin)

abbrev hN := t.x.cut.toValid.residual_eq t.accepted
abbrev cut := Paired.cut t.x.q t.x.C t.x.π t.x.e t.E t.x.cut.toValid t.W t.hw
  t.x.C.residual t.hN
abbrev geometry := Paired.geometry t.x.q t.x.C t.x.π t.x.e t.E t.x.cut.toValid t.W t.hw
  t.x.C.residual t.hN t.x.L t.x.geometry.action t.x.geometry.degree t.x.geometry.linked
  t.x.geometry.rows
abbrev gamma := Centers.classBound t.Z t.x.gamma
abbrev Pair := GeneratorCoset (t.x.H × t.x.H)

open Callback

variable (hd : 5 ≤ t.x.d) (hm : t.x.L.Masked) (p : t.Pair)

def job : FrameJob := by
  letI : ∀ i, (t.E i).Normal := t.normal
  letI : (product t.x.π t.x.e (Direct.centers t.E)).Normal := t.centers_normal
  exact {
    d := t.x.d
    hd := hd
    measure := t.x.measure
    n := t.x.n + t.x.n
    s := t.x.s
    H := t.H
    Q := t.x.Q
    I := t.x.I
    C := t.C
    B := t.B
    gen := t.gen
    N := t.N
    L := t.L
    mask := t.mask hm
    G := pairs (MonoidHom.id t.x.G) t.Z
    K := fun i => row t.E i
    q := Paired.denote t.x.q t.Z
    π := Centers.top t.x.π t.Z
    e := decomposition t.x.π t.x.e t.E
    cut := t.cut
    geometry := t.geometry
    gamma := t.gamma
    z := t.test p }

def Answers (l : Script) (b : Option t.Pair) : Prop :=
  ∃ r, (t.job hd hm p).Answers l r ∧ b = r.map (GeneratorCoset.project t.read)

namespace Input

section
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]
variable {α : Type} {Γ : Context α} {t : α → Twin} (h : Input Γ t)
    (hd : ∀ i, 5 ≤ (t i).x.d) (hm : ∀ i, (t i).x.L.Masked)
    (p : ∀ i, (t i).Pair)
    (hp : Word Γ (fun i => coset (t i).square (p i)))
include h hp

theorem presentation : Presentation Γ (fun i => (t i).job (hd i) (hm i) (p i)) :=
  ⟨h.chart.degree,h.chart.work,h.chart.data.measure,h.degree,h.chart.data.topDegree,
    h.key,h.cover,h.top,h.roots,h.residual,h.left p hp,h.right p⟩

end

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]
variable {α : Type} {Γ : Context α} {t : α → Twin} (h : Input Γ t)
    (hd : ∀ i, 5 ≤ (t i).x.d) (hm : ∀ i, (t i).x.L.Masked)
    (p : ∀ i, (t i).Pair)
    (hp : Word Γ (fun i => coset (t i).square (p i)))
include h hp

theorem run (W : Traversal) (l : α → Script) (b : ∀ i, Option (t i).Pair)
    (ans : ∀ i, (t i).Answers (hd i) (hm i) (p i) (l i) (b i)) :
    Plays Γ l (fun i => reply (t i).square (b i)) := by
  choose r solved hb using ans
  have hw := (h.presentation hd hm p hp).run W l r solved
  exact hw.congr (fun _ => rfl) (fun i =>
    ((t i).restore_eq (r i)).trans (congrArg (reply (t i).square) (hb i).symm))

end Input
end Twin
end GI.Quartic.Large.Linear.Jobs.ChartRAM
