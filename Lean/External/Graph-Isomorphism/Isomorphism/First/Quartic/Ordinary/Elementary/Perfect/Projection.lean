module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Window
public import GIMachine.Quartic.Affine.Change.Outside

@[expose] public section

/-!
# Projecting the affine coordinates to the orbit window

The coordinate constructor transports along equality of subspaces.
Eliminate this proof argument before starting the formula computation.
It changes neither the projected generators nor any serialized row.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic GI.FiniteAlgebra

namespace Projection

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (c : Coordinates (ZMod p) V) (rs : List V) (W : Submodule (ZMod p) V)
    (h : rowSpan (ZMod p) rs = W)

def coords : Coordinates (ZMod p) (V ⧸ W) := h ▸ c.outside rs

theorem basis : (coords c rs W h).gens = c.gens.map W.mkQ := by subst W; rfl

theorem one (v : V) :
    Elimination.row (c.outside rs).tests ((rowSpan (ZMod p) rs).mkQ v) =
      Elimination.row (coords c rs W h).tests (W.mkQ v) := by subst W; rfl

theorem many (l : List V) :
    Elimination.rows (c.outside rs).tests (l.map (rowSpan (ZMod p) rs).mkQ) =
      Elimination.rows (coords c rs W h).tests (l.map W.mkQ) := by subst W; rfl

end Projection

namespace Source

variable (u : Source) (a : u.Orbit)

theorem basis_eq : (u.coords a).gens = u.N.coords.gens.map (u.window a).mkQ :=
  Projection.basis _ _ _ (u.w.orbitRows_span u.s.gamma a)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))

include ha

theorem project (v : ∀ i, (u i).N.V)
    (hv : Word Γ (fun i => Elimination.row (u i).N.coords.tests (v i))) :
    Word Γ (fun i => Elimination.row ((u i).coords (a i)).tests
      (((u i).window (a i)).mkQ (v i))) := by
  have d := h.basic.leaf
  exact (Affine.Change.project_one (fun i => (u i).N.coords) (fun i => (u i).fixed (a i))
    v d.prime d.width (h.fixed a ha) hv).congr fun i =>
      Projection.one _ _ _ ((u i).w.orbitRows_span (u i).s.gamma (a i)) (v i)

theorem projectList (v : ∀ i, List (u i).N.V)
    (hv : Word Γ (fun i => Elimination.rows (u i).N.coords.tests (v i))) :
    Word Γ (fun i => Elimination.rows ((u i).coords (a i)).tests
      ((v i).map ((u i).window (a i)).mkQ)) := by
  have d := h.basic.leaf
  exact (Affine.Change.project_many (fun i => (u i).N.coords) (fun i => (u i).fixed (a i))
    v d.prime d.width (h.fixed a ha) hv).congr fun i =>
      Projection.many _ _ _ ((u i).w.orbitRows_span (u i).s.gamma (a i)) (v i)

theorem basis : Word Γ (fun i => Elimination.rows ((u i).coords (a i)).tests
    ((u i).coords (a i)).gens) := by
  apply (h.projectList a ha (fun i => (u i).N.coords.gens) h.basic.leaf.basis).congr
  intro i
  exact congrArg (Elimination.rows ((u i).coords (a i)).tests) ((u i).basis_eq (a i)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
