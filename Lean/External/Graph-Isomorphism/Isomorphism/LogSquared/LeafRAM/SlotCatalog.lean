module

public import Isomorphism.LogSquared.LeafRAM.SlotMatrix
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-! # Reading generators and matrices on the active nonabelian factors

For each slot we retain two lists. The first generates its full stabilizer.
The second comes from the upper term of the chief series and spans the
simple group after taking the quotient by the displayed denominator.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

namespace Root
open GI.RAM.First.Atom GI.Abelian.Heavy

variable (x : Root) (a : x.chief.activeSlots)

abbrev keepers : List (x.chief.slotFix a) :=
  x.chief.activeGenerators a

abbrev onPoints (g : x.chief.slotFix a) : Perm x.s :=
  x.act (x.last.embed g.val)

abbrev upperList : List (x.chief.activeSeries.upper a.1.val) :=
  Compute.full (x.chief.upper a.1.val.val)

abbrev innerList : List (x.chief.slotFix a) :=
  (x.upperList a).map (x.chief.upperFix a)

def kernelList : List (Perm x.s) :=
  let i := x.chief.activeRead.symm a
  (x.chief.activeDenominator i.1 i.2).map (x.act.comp x.last.embed)

def slotBlock (l : List (x.chief.slotFix a)) :=
  Driver.frame ((Codec.permutation x.s).list.put (l.map (x.onPoints a))) ++
    fields (List.ofFn fun j => x.slotMatrix a (l.get j))

def slotRecord :=
  header (x.localSize a) (header a.1.val.val.val
    (Driver.frame ((Codec.permutation x.s).list.put (x.kernelList a)) ++
    (Driver.frame (x.slotBlock a (x.innerList a)) ++ x.slotBlock a (x.keepers a))))

def catalog := fields (List.ofFn fun i => x.slotRecord (x.chief.activeRows.get i))

def withSlots := Driver.frame x.reply ++ x.catalog

variable {z : α → Root} (h : Word Γ (fun i => (z i).packet))
    (j : ∀ i, (z i).chief.activeSlots)
    (hj : Spectral.At Γ (fun i => (z i).chief.activeRows) j)

include h hj

theorem blockRead (l : ∀ i, List ((z i).chief.slotFix (j i)))
    (r : PermList Γ (fun i => (l i).map ((z i).onPoints (j i)))) :
    Word Γ (fun i => (z i).slotBlock (j i) (l i)) := by
  let t := layers (z := z) h
  let f := fun i => (z i).onPoints (j i)
  let n := fun i => (l i).length
  have m := Probe.count (l := l) (f := f) r
  have rows := Probe.entries (l := l) (f := f) r t.data.degree
  refine (Fields.frame_word r).append ?_
  refine Fields.tabulate (n := n)
    (f := fun i b => (z i).slotMatrix (j i) ((l i).get b)) m ?_
  exact matrixRead (z := fun v : Σ i, Fin (n i) => z v.1)
    (h.liftFin n) (fun v => j v.1) (hj.liftFin n) (fun v => (l v.1).get v.2) rows

theorem innerRead :
    PermList Γ (fun i => ((z i).innerList (j i)).map ((z i).onPoints (j i))) := by
  let t := layers (z := z) h
  let b := fun i => (j i).1.val
  apply Word.congr (t.fullUpper b (t.activeCells j hj).1)
  intro i
  apply congrArg (Codec.permutation _).list.put
  dsimp only
  erw [t.upper_act b i,innerList,List.map_map]
  rfl

theorem recordRead : Word Γ (fun i => (z i).slotRecord (j i)) := by
  let t := layers (z := z) h
  let key := fun i => (z i).chief.activeRead.symm (j i)
  obtain ⟨r,s⟩ := t.activeCells j hj
  have ls := t.activeDenominator (fun i => (key i).1) r (fun i => (key i).2) s
  have inside := blockRead (z := z) h j hj (fun i => (z i).innerList (j i))
    (innerRead (z := z) h j hj)
  have outside := blockRead (z := z) h j hj (fun i => (z i).keepers (j i)) (t.activeGens j hj)
  exact (slotDim t j hj).put.append (r.put.append
    ((Fields.frame_word ls).append ((Fields.frame_word inside).append outside)))

omit h hj in
theorem catalogRead {w : α → Root} (hw : Word Γ (fun i => (w i).packet)) :
    Word Γ (fun i => (w i).catalog) := by
  let n := fun i => (w i).chief.activeRows.length
  refine Fields.tabulate (n := n)
    (f := fun i b => (w i).slotRecord ((w i).chief.activeRows.get b))
    (layers (z := w) hw).activeLength ?_
  exact recordRead (z := fun v : Σ i, Fin (n i) => w v.1) (hw.liftFin n)
    (fun v => (w v.1).chief.activeRows.get v.2) ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩

omit h hj in
theorem tableProgram : CoreRAM.Polynomial packet withSlots := by
  apply CoreRAM.polynomial
  intro α Γ v hv
  have t := data (z := v) hv
  have w : Word Γ (fun i => (v i).reply) :=
    (Fields.frame_word (readField (z := v) hv)).append
      ((Fields.frame_word t.project).append (t.child.dimension.put.append t.child.write))
  exact (Fields.frame_word w).append (catalogRead (w := v) hv)

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
