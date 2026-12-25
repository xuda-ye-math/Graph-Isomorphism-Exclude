module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Packet
public import GIMachine.Quartic.Solvable.Cut.Result
public import GIMachine.Quartic.Solvable.Evaluate.Result
public import GIMachine.Quartic.Elimination.Intersect

@[expose] public section

/-!
# The two endpoint jobs at a stable cut

The first call acts on intersections with the cut. For the second
call the quotient is restricted to the stabilizer returned by the
first call and the target is translated by the inverse representative.
The row counts, including dependent and zero rows, are unchanged.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.Faithful GI.FiniteAlgebra
open GI.FiniteAlgebra.Dispatch (Rows)

namespace Job

variable (X : Job)

def restrict (s : List X.N.G) (w : X.N.G) : Job :=
  ⟨X.toFrame.restrict s,X.request.restrict s w⟩

def lower (C : X.N.Cut) : Job :=
  ⟨X.toFrame.lower C,X.request.interior C⟩

def upper (C : X.N.Cut) : Job :=
  ⟨X.toFrame.upper C,X.request.exterior C⟩

def second (C : X.N.Cut) (v : GeneratorCoset X.N.G) : Job :=
  (X.upper C).restrict v.generators v.rep

def counts := X.request.rs.length + X.request.ts.length

theorem restrict_counts (s : List X.N.G) (w : X.N.G) :
    (X.restrict s w).counts = X.counts := by
  exact congrArg (X.request.rs.length + ·) (List.length_map (X.N.action.act w⁻¹))

theorem upper_counts (C : X.N.Cut) : (X.upper C).counts = X.counts := by
  exact congrArg₂ Nat.add (List.length_map C.U.mkQ) (List.length_map C.U.mkQ)

theorem inner_length (C : X.N.Cut) (u : List X.N.V) :
    (Rows.inner C u).length = u.length := by
  have e := Coordinates.innerRows_map (RowSpace.intersect X.N.coords u C.rows)
    C.U (by rw [RowSpace.intersect_span]; exact inf_le_right)
  exact ((List.length_map C.U.subtype).symm.trans (congrArg List.length e)).trans
    (RowSpace.intersect_length ..)

theorem lower_counts (C : X.N.Cut) : (X.lower C).counts = X.counts := by
  exact congrArg₂ Nat.add (X.inner_length C X.request.rs) (X.inner_length C X.request.ts)

end Job

variable {α : Type} {Γ : Formula.Context α} {X : α → Job}

namespace Input

variable (h : Input Γ X)
include h

theorem restrict (s : ∀ i, List (X i).N.G)
    (hs : PermList Γ (fun i => (s i).map (X i).act))
    (w : ∀ i, (X i).N.G) (hw : Scan.Table Γ (fun i => (X i).act (w i))) :
    Input Γ (fun i => (X i).restrict (s i) (w i)) := by
  refine ⟨h.toData.restrict Solvable.evaluates s hs,h.source,?_⟩
  refine h.toData.applyRows Solvable.evaluates (fun i => (w i)⁻¹) ?_
    (fun i => (X i).request.ts) h.target
  apply Word.congr (hw.inv h.degree)
  intro i
  dsimp only
  rw [map_inv]

variable (C : ∀ i, (X i).N.Cut) (hc : Word Γ (fun i => (X i).rows (C i).rows))
include hc

theorem upper : Input Γ (fun i => (X i).upper (C i)) :=
  ⟨h.toData.upper C hc,
    h.toData.project C hc (fun i => (X i).request.rs) h.source,
    h.toData.project C hc (fun i => (X i).request.ts) h.target⟩

theorem inner (u : ∀ i, List (X i).N.V)
    (hu : Word Γ (fun i => (X i).rows (u i))) :
    Word Γ (fun i => ((X i).toFrame.lower (C i)).rows (Rows.inner (C i) (u i))) := by
  apply Word.congr (Elimination.intersect (p := fun i => (X i).p)
    (V := fun i => (X i).N.V) (fun i => (X i).N.coords) u
    (fun i => (C i).rows) h.prime h.width hu hc)
  intro i
  rw [(X i).toFrame.lower_rows,Rows.inner,Coordinates.innerRows_map]

theorem lower : Input Γ (fun i => (X i).lower (C i)) :=
  ⟨h.toData.lower Solvable.evaluates C hc,
    h.inner C hc (fun i => (X i).request.rs) h.source,
    h.inner C hc (fun i => (X i).request.ts) h.target⟩

theorem second (v : ∀ i, GeneratorCoset (X i).N.G)
    (hs : PermList Γ (fun i => (v i).generators.map (X i).act))
    (hw : Scan.Table Γ (fun i => (X i).act (v i).rep)) :
    Input Γ (fun i => (X i).second (C i) (v i)) :=
  (h.upper C hc).restrict (fun i => (v i).generators) hs (fun i => (v i).rep) hw

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
