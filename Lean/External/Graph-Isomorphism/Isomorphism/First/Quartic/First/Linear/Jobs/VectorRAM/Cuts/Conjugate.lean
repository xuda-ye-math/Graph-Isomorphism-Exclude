module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cuts.Addresses
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# The action on numbered projectors

A permutation acts on projectors by conjugation. The inverse appears
on the left because the underlying action is a right action. Both
matrices are evaluated on the original cover, with the quotient used
only to identify the resulting permutation.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

open GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)

namespace Cuts

open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.FiniteAlgebra GI.Abelian

variable {q : Jobs.Transport.Query}

abbrev action (r : q.A.Restriction) := Types.action q.A.linear r.B

def perm (r : q.A.Restriction) :=
  (address r).permCongrHom.toMonoidHom.comp (action r).toPerm

abbrev move (r : q.A.Restriction) (g : q.N.G) (b : Point r) :=
  (action r).toPerm (q.A.denote g) b

theorem conjugate (r : q.A.Restriction) (g : q.N.G) (b : Point r) :
    (move r g b).val.val =
      q.N.action.act g⁻¹ * (b.val.val * q.N.action.act g) := by
  ext v
  change q.A.linear.onEnd.act (q.A.denote g)⁻¹ b.val.val v =
    q.N.action.act g⁻¹ (b.val.val (q.N.action.act g v))
  rw [q.A.linear.onEnd_apply,inv_inv,← map_inv,q.A.acts,q.A.acts]

namespace Given

variable {r : ∀ i, (x i).A.Restriction} (h : Given Γ x r)

include h

theorem operator (g : ∀ i, (x i).N.G) (hg : Scan.Table Γ (fun i => cover (x i).N (g i))) :
    Word Γ (fun i => Elimination.row (tests (x i)) ((x i).N.action.act (g i))) :=
  (Split.Presentation.affine h.ready.data).endPack
    (fun i => (x i).N.action.act (g i)) (Split.Presentation.matrix h.ready.data g hg)

theorem moved (g : ∀ i, (x i).N.G) (hg : Scan.Table Γ (fun i => cover (x i).N (g i)))
    (b : ∀ i, Point (r i)) (hb : Word Γ (fun i => Elimination.row (tests (x i)) (b i).val.val)) :
    Word Γ (fun i => Elimination.row (tests (x i)) (move (r i) (g i) (b i)).val.val) := by
  have a := Split.Presentation.affine h.ready.data
  have hi : Scan.Table Γ (fun i => cover (x i).N (g i)⁻¹) :=
    Word.congr (hg.inv h.ready.data.degree) (fun i =>
      congrArg (Codec.permutation _).put (map_inv (cover (x i).N) (g i)).symm)
  have t := a.endMul _ _ hb (h.operator g hg)
  have u := a.endMul _ _ (h.operator (fun i => (g i)⁻¹) hi) t
  exact u.congr fun i => congrArg (Elimination.row (tests (x i)))
    (conjugate (r i) (g i) (b i)).symm

theorem table (g : ∀ i, (x i).N.G) (hg : Scan.Table Γ (fun i => cover (x i).N (g i))) :
    Scan.Table Γ (fun i => perm (r i) ((x i).A.denote (g i))) := by
  let n := fun i => (r i).points.length
  let b := fun z : Σ i, Fin (n i) => (address (r z.1)).symm z.2
  have w := (h.liftFin n).lookup Sigma.snd (Num.finIndex Γ n)
  have v := (h.liftFin n).moved (fun z => g z.1) (hg.liftFin n) b w
  exact Scan.table (k := n) (p := fun i => perm (r i) ((x i).A.denote (g i))) h.count
    ((h.liftFin n).locate (fun z => move (r z.1) (g z.1) (b z)) v)

theorem generators :
    PermList Γ (fun i => (r i).roster.generators.map (perm (r i))) := by
  let n := fun i => (x i).N.gens.length
  have g := Atom.Probe.entries (l := fun i => (x i).N.gens)
    (f := fun i g => cover (x i).N g) h.ready.data.columns.gens h.ready.data.degree
  have hp := Atom.Probe.mapTables (l := fun i => (x i).N.gens)
    (n := fun i => (r i).points.length)
    (fun i g => perm (r i) ((x i).A.denote g)) h.ready.data.count
    ((h.liftFin n).table (fun z => (x z.1).N.gens.get z.2) g)
  apply Word.congr hp
  intro i
  simp only [Restriction.roster,List.map_map]
  rfl

end Given

end Cuts

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

