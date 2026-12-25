module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Pairing

@[expose] public section

/-!
# Columns of the common-top pair chart

The paired ambient group uses the whole top kernel in the second
coordinate. Entering a proposed pair is a membership test in its
faithful image, followed by identity on failure. The residual list
has independent copies on the two sides.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height
open GI.RAM.First.Quartic.Inflation.Affine.Principal

namespace Pairing

variable (t : Pairing)

theorem numbered (a : t.H) : t.square (t.read a) = t.H.subtype a :=
  Paired.numbered t.x.q t.Z a

theorem read_rows (s : List t.x.H) :
    (t.generators s).map t.read = Cover.graph s t.W := by
  apply Paired.read_pack
  rw [Paired.ambient_graph t.x.q t.Z t.W t.hw]
  exact inf_le_right

theorem numbered_rows (s : List t.H) :
    s.map t.H.subtype = (s.map t.read).map t.square := by
  rw [List.map_map]
  exact List.map_congr_left fun a _ => (t.numbered a).symm

theorem generators_eq (s : List t.x.H) :
    (t.generators s).map t.H.subtype = (Cover.graph s t.W).map t.square := by
  rw [t.numbered_rows,t.read_rows]

theorem top_eq :
    t.B.map t.top = (Cover.graph t.x.B t.W).map
      (fun a => t.x.Q.subtype (t.x.C.top a.1)) := by
  change t.B.map (fun a => t.x.Q.subtype (t.x.C.top (Paired.visible t.x.q t.Z a).1)) = _
  rw [Paired.visible_eq,← t.read_rows t.x.B,List.map_map]
  rfl

theorem member (a : t.x.H × t.x.H) :
    t.x.C.view.member t.W (a.1 * a.2⁻¹) ↔ t.square a ∈ listGroup (t.B.map t.H.subtype) := by
  rw [Paired.test_iff t.x.q t.Z t.x.C t.W t.hw,listGroup_map,t.gen,Subgroup.map_top,
    Subgroup.subtype_range]
  constructor
  · exact fun h => ⟨a,h,rfl⟩
  rintro ⟨b,hb,he⟩
  exact (Wreath.square_injective _ t.x.H.subtype_injective he : b = a) ▸ hb

open scoped Classical in
theorem enter_eq (a : t.x.H × t.x.H) :
    t.H.subtype (t.enter a) =
    if t.square a ∈ listGroup (t.B.map t.H.subtype) then t.square a else 1 := by
  unfold enter Paired.enter
  split
  · rename_i h
    rw [ite_eq_left ((t.member a).mp h)]
    rfl
  rename_i h
  rw [ite_eq_right (mt (t.member a).mpr h),map_one]

theorem restore_eq (r : Option (GeneratorCoset t.H)) :
    reply t.H.subtype r = reply t.square (r.map (GeneratorCoset.project t.read)) := by
  cases r with
  | none => rfl
  | some b =>
    simp only [reply,Option.map_some,GeneratorCoset.project,t.numbered_rows b.generators,t.numbered]

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {t : α → Pairing} (h : Input Γ t)

include h

theorem graph (s : ∀ i, List (t i).x.H)
    (hs : PermList Γ (fun i => (s i).map (t i).x.H.subtype)) :
    PermList Γ (fun i => (Cover.graph (s i) (t i).W).map (t i).square) :=
  h.twin.graph s (fun i => (t i).W) hs h.chart.roots

theorem top : PermList Γ (fun i => (t i).B.map (t i).top) := by
  have hw := lifted_first (fun i => (t i).x.Q.subtype.comp (t i).x.C.top)
    (fun i => (t i).x.H.subtype) (fun i => (t i).x.B) (fun i => (t i).W)
    (fun _ => id) h.chart.top h.chart.roots h.chart.data.topDegree
  apply Word.congr hw
  intro i
  exact congrArg (Codec.permutation _).list.put (t i).top_eq.symm

theorem generators (s : ∀ i, List (t i).x.H)
    (hs : PermList Γ (fun i => (s i).map (t i).x.H.subtype)) :
    PermList Γ (fun i => ((t i).generators (s i)).map (t i).H.subtype) :=
  Word.congr (h.graph s hs)
    (fun i => congrArg (Codec.permutation _).list.put ((t i).generators_eq (s i)).symm)

theorem cover : PermList Γ (fun i => (t i).B.map (t i).H.subtype) :=
  h.generators (fun i => (t i).x.B) h.chart.cover

theorem roots : PermList Γ (fun i => (t i).C.roots.map (t i).H.subtype) :=
  h.generators (fun i => (t i).x.C.roots) h.chart.roots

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
  dsimp only [Pairing.pack,Paired.pack]
  rw [List.map_map]
  rfl

theorem independent : PermList Γ (fun i =>
    (productGenerators (t i).x.C.residual (t i).x.C.residual).map (t i).square) := by
  have r := h.chart.residual (fun i => (t i).selected)
  exact Diagonal.product (fun i => (t i).x.H.subtype) h.chart.data.degree
    (fun i => (t i).x.C.residual) (fun i => (t i).x.C.residual) r r

theorem residual : PermList Γ (fun i => (t i).N.map (t i).H.subtype) :=
  h.pack (fun i => productGenerators (t i).x.C.residual (t i).x.C.residual) h.independent

theorem encode (p : ∀ i, (t i).Pair)
    (hp : Word Γ (fun i => coset (t i).square (p i))) :
    Word Γ (fun i => coset (t i).H.subtype ((t i).encode (p i))) := by
  obtain ⟨hs,hr⟩ := parts (fun i => (t i).square) p h.degree hp
  exact Word.append (h.pack (fun i => (p i).generators) hs) (h.enter (fun i => (p i).rep) hr)

end Input

end Pairing

end GI.Quartic.Large.Linear.Jobs.AttachRAM
