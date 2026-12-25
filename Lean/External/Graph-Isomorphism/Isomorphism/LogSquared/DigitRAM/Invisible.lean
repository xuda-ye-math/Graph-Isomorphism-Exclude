module

public import Isomorphism.LogSquared.DigitRAM.Site

@[expose] public section

/-! # Computing joint relations without a second radical computation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM.Fiber
open GI.Vector.Affine GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Faithful
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Coordinate
open GI.LogSquared.ScalarTable
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
    (hs : N.action.Simple) (x : N.VectorPair)
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
namespace Site
variable {s : α → Site j r} (h : Shown Γ s)
include h

open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

theorem Shown.invisible :
    PermList Γ (fun i => (invisible (s i).A (s i).u.M.gens).map (s i).u.u) := by
  let t := fun i => view (s i).u.view
  let f := fun i => (s i).A.val.map
  let l := fun i => (s i).u.M.gens
  have hm : PermList Γ (fun i => (l i).map (t i).act) := by
    apply Word.congr h.data.data.perms
    intro i
    simp only [t,l,view_act]
  have hz := Atom.Pointwise.kernelList t l
    (fun i => RightAction.ofPerm (f i)) (fun _ => Equiv.refl _)
    (fun i => List.finRange (s i).A.val.size) (fun _ => List.map_id _)
    h.data.data.degree hm h.size (by
      apply Word.congr h.map
      intro i
      dsimp only
      rw [RightAction.toPerm_ofPerm]
      rfl)
  let a := fun i => (s i).u.M.π.kernelList (RightAction.ofPerm (f i))
    (s i).u.M.points (List.finRange _) (l i)
  have hd : PermList Γ (fun i => (a i).map (searchView (s i).u.view).act) := hz
  apply Word.congr (Atom.Pointwise.reduced (fun i => searchView (s i).u.view) a h.data.data.degree hd)
  intro i
  dsimp only
  rw [search_act]
  rfl

theorem Shown.relations :
    PermList Γ (fun i => (s i).H.relations.map (s i).u.u) := by
  have e := h.data.data.degree
  have a : Word Γ (fun i => Solvable.reply (s i).u.u (some (lifts (s i).A))) := by
    apply Word.congr ((Word.bit Γ true).append (Word.append h.invisible (Scan.Table.identity e)))
    intro i
    simp only [Solvable.reply,lifts,GeneratorCoset.project,Option.map_some,map_one]
    rfl
  have t := Affine.Scalar.present h.data.data (fun i => (s i).u.view)
    (fun i => (s i).u.hs) (fun i => probe (s i).x) h.row h.row
    (fun i => lifts (s i).A) a (fun i => projective (s i).A (s i).x)
  exact (Solvable.parts (fun i => (s i).u.u)
    (fun i => reply (s i).A (s i).u.hs (s i).x) e t).1

end Site

end GI.LogSquared.DigitRAM.Fiber
end
