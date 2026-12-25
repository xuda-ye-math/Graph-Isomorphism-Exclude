module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Graph

@[expose] public section

/-!
# Handling an arbitrary left coset of pairs

The guard of the proof is not an alignment test on the left input.
Check each table against the paired ambient group and replace just a
failing table by the identity. The right coset is the equality graph
with identity representative.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Abelian.Preliminary.Centers

open GI.RAM.First.Quartic.Inflation.Affine.Principal

namespace Twin

variable {α β : Type} {Γ : Context α} {t : α → Twin}

namespace Input

variable (h : Input Γ t)
include h

theorem enter (a : ∀ i, (t i).x.H × (t i).x.H)
    (ha : Scan.Table Γ (fun i => (t i).square (a i))) :
    Scan.Table Γ (fun i => (t i).H.subtype ((t i).enter (a i))) := by
  have hm := h.cover.member ha h.degree
  apply Word.congr (Word.iteEq hm (Num.const Γ 1) ha (Scan.Table.identity h.degree))
  intro i
  dsimp only
  rw [(t i).enter_eq]
  by_cases p : (t i).square (a i) ∈ listGroup ((t i).B.map (t i).H.subtype)
  · rw [bit_true p,ite_eq_left rfl,ite_eq_left p]
  rw [bit_false p,ite_eq_right Nat.zero_ne_one,ite_eq_right p]

theorem pack (s : ∀ i, List ((t i).x.H × (t i).x.H))
    (hs : PermList Γ (fun i => (s i).map (t i).square)) :
    PermList Γ (fun i => ((t i).pack (s i)).map (t i).H.subtype) := by
  let n := fun i => (s i).length
  let u := fun i => ⇑(t i).square
  have h₁ := Atom.Probe.count (l := s) (f := u) hs
  have h₂ := Atom.Probe.entries (l := s) (f := u) hs h.degree
  have h₃ := (h.liftFin n).enter (fun z => (s z.1).get z.2) h₂
  have h₄ := Atom.Probe.mapTables (l := s)
    (fun i a => (t i).H.subtype ((t i).enter a)) h₁ h₃
  apply Word.congr h₄
  intro i
  dsimp only [Twin.pack,Paired.pack]
  rw [List.map_map]
  rfl

theorem left (p : ∀ i, GeneratorCoset ((t i).x.H × (t i).x.H))
    (hp : Word Γ (fun i => coset (t i).square (p i))) :
    Word Γ (fun i => coset (t i).H.subtype ((t i).test (p i)).left) := by
  obtain ⟨hs,hr⟩ := parts (fun i => (t i).square) p h.degree hp
  exact Word.append (h.pack (fun i => (p i).generators) hs) (h.enter (fun i => (p i).rep) hr)

theorem right (p : ∀ i, GeneratorCoset ((t i).x.H × (t i).x.H)) :
    Word Γ (fun i => coset (t i).H.subtype ((t i).test (p i)).right) :=
  Word.append (h.relations (fun i => (t i).x.B) h.chart.cover) (Scan.Table.identity h.degree)

end Input
end Twin
end GI.Quartic.Large.Linear.Jobs.ChartRAM
