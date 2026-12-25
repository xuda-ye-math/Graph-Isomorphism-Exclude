module

public import Isomorphism.LogSquared.QuotientRAM.Pairing

@[expose] public section

/-! # One column of the paired projection matrix -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.RAM.First.Affine.Chart.Seed
namespace Piece

variable {c} (P : Piece c)

abbrev chart := upperView P.job

abbrev pairAct := (Atom.General.Paired.view P.chart P.chart).act

def column (j r : P.Index) : List (Perm (m+m)) :=
  P.seedList.map fun g =>
    P.pairAct (if j = r then g else 1, P.job.move (P.pos r) g)

theorem chart_act (g : P.group) : P.chart.act g = P.action g :=
  DFunLike.congr_fun (upperAct P.job) g

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (p : ∀ i, Piece (z i)) (h : Given p Γ)

theorem chartList (l : ∀ i, List (p i).group)
    (k : PermList Γ (fun i => (l i).map (p i).action)) :
    PermList Γ (fun i => (l i).map (p i).chart.act) := by
  apply Word.congr k
  intro i
  exact congrArg (Codec.permutation (n i)).list.put (List.map_congr_left fun g _ =>
    ((p i).chart_act g).symm)

include h

theorem column_list (j r : ∀ i, (p i).Index) (hj : Num Γ (fun i => (j i).val))
    (hr : Num Γ (fun i => (r i).val)) :
    PermList Γ (fun i => (p i).column (j i) (r i)) := by
  let v := fun i => (p i).chart
  let l := fun i => (p i).seedList
  let x := fun i (g : (p i).group) => if j i = r i then g else 1
  let y := fun i (g : (p i).group) => (p i).job.move ((p i).pos (r i)) g
  have seed := chartList p l (seed_and_orbit p h).2.1
  have left := Pairing.tagged v l (fun _ a => a) j r hj hr h.cover.degree seed
  have rows := chartList p (fun i => (p i).block (r i)) (block_list p h r hr)
  have right : PermList Γ (fun i => (l i).map (fun g => (v i).act (y i g))) := by
    apply Word.congr rows
    intro i
    exact congrArg (Codec.permutation (n i)).list.put
      (List.map_map (l := l i) (f := y i) (g := (v i).act))
  exact Pairing.join v v l x y h.cover.degree h.cover.degree left right

end Piece

end GI.LogSquared.QuotientChief
end
