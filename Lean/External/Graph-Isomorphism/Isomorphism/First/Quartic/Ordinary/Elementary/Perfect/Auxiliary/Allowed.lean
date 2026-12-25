module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Choose

@[expose] public section

/-!
# The allowed chart coset

For every homogeneous generator of the top, recompute the chosen
lift after multiplying the representative. Its quotient by the
original lift is a homogeneous generator of the synchronised
group. Append the ordered kernel list before passing to the image.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Types

namespace Source

variable (u : Source)

abbrev difference (q y : u.Top) := u.choose (y * q) * (u.choose q)⁻¹
abbrev rowAnswer : Option (GeneratorCoset u.Sync) := u.pair.2.map fun z =>
  complete z u.choose (u.kernels z.rep)
abbrev allowed := u.rowAnswer.map (GeneratorCoset.project u.fullChart.rangeRestrict)

end Source

private theorem completeWord {α : Type} {Γ : Formula.Context α} {G Q : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (Q i)] {m n : α → ℕ}
    (u : ∀ i, G i →* Perm (m i)) (v : ∀ i, Q i →* Perm (n i))
    (t : ∀ i, Option (GeneratorCoset (Q i))) (s : ∀ i, Q i → G i)
    (k : ∀ i, Q i → List (G i)) (V : Word Γ (fun i => Solvable.reply (v i) (t i)))
    (a : PermList Γ (fun i => ((Solvable.generators (t i)).map (fun y =>
      s i (y * Solvable.representative (t i)) * (s i (Solvable.representative (t i)))⁻¹)).map (u i)))
    (b : PermList Γ (fun i => (k i (Solvable.representative (t i))).map (u i)))
    (c : Scan.Table Γ (fun i => u i (s i (Solvable.representative (t i))))) :
    Word Γ (fun i => Solvable.reply (u i) ((t i).map fun z => complete z (s i) (k i z.rep))) := by
  apply Word.congr (V.iteTop ((Word.bit Γ true).append (Word.append (a.append b) c))
    (Word.bit Γ false))
  intro i
  dsimp only
  cases t i with
  | none => rfl
  | some z =>
    simp only [Solvable.generators,Solvable.representative,Option.map_some,Option.getD_some,
      GeneratorCoset.project,complete,List.map_append,Solvable.reply]
    rfl

private theorem imageWord {α : Type} {Γ : Formula.Context α} {G : α → Type}
    [∀ i, Group (G i)] {m : α → ℕ}
    (f : ∀ i, G i →* Perm (m i)) (b : ∀ i, Option (GeneratorCoset (G i)))
    (hb : Word Γ (fun i => Solvable.reply (f i) (b i))) :
    Word Γ (fun i => Solvable.reply (f i).range.subtype
      ((b i).map (GeneratorCoset.project (f i).rangeRestrict))) :=
  Rows.Paired.project (fun i => (f i).range.subtype) (fun i => (f i).rangeRestrict)
    f b (fun _ => rfl) hb

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

variable (M : Word Γ (fun i => (u i).rowMatrix))
include M

section

variable (q : ∀ i, (u i).Top)
    (hq : Scan.Table Γ (fun i => (u i).projected.action (q i)))

include hq

theorem difference (y : ∀ i, (u i).Top)
    (hy : Scan.Table Γ (fun i => (u i).projected.action (y i))) :
    Scan.Table Γ (fun i => (u i).fullChart ((u i).difference (q i) (y i))) := by
  have hd := h.chartDegree hw
  have hp := h.choose M (fun i => y i * q i)
    (Word.congr (hy.mul hq h.basic.degree) (fun _ => by simp only [map_mul])) hw
  apply Word.congr (hp.mul ((h.choose M q hq hw).inv hd) hd)
  intro i
  dsimp only [Source.difference]
  erw [map_mul,map_inv]

theorem differences (l : ∀ i, List (u i).Top)
    (hl : PermList Γ (fun i => (l i).map (u i).projected.action)) :
    PermList Γ (fun i => ((l i).map ((u i).difference (q i))).map (u i).fullChart) := by
  let v := fun i => (l i).length
  let f := fun i y => (u i).fullChart ((u i).difference (q i) y)
  have hd := (h.liftFin v).difference (hw.liftFin v) (M.liftFin v) (fun j => q j.1)
    (hq.liftFin v) (fun j => (l j.1).get j.2)
    (Atom.Probe.entries (l := l) (f := fun i => (u i).projected.action) hl h.basic.degree)
  apply Word.congr (Atom.Probe.mapTables (l := l) f (hl.count.congr fun _ => List.length_map _) hd)
  intro i
  dsimp only [f]
  erw [List.map_map]
  rfl

end

variable (V : Word Γ (fun i => (u i).topAnswer))
include V

set_option maxHeartbeats 260000 in
theorem rowAnswer :
    Word Γ (fun i => Solvable.reply (u i).fullChart (u i).rowAnswer) := by
  let z := fun i => (u i).pair.2
  let q := fun i => Solvable.representative (z i)
  let l := fun i => Solvable.generators (z i)
  obtain ⟨hl,hq⟩ := Solvable.parts (fun i => (u i).projected.action) z h.basic.degree V
  exact completeWord (fun i => (u i).fullChart) (fun i => (u i).projected.action)
    z (fun i => (u i).choose) (fun i => (u i).kernels) V
    (h.differences hw M q hq l hl) (h.kernels M q hq hw) (h.choose M q hq hw)

set_option maxHeartbeats 260000 in
theorem allowed :
    Word Γ (fun i => Solvable.reply (u i).numberedChart.action (u i).allowed) :=
  imageWord (fun i => (u i).fullChart) (fun i => (u i).rowAnswer) (h.rowAnswer hw M V)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
