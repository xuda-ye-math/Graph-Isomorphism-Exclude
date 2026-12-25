module

public import Isomorphism.LogSquared.InnerRAM.Seek

@[expose] public section

/-! # Trying all ordered point pairs on the faithful domain -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



namespace Ready

variable {α : Type} {Γ : Context α} {T : α → Test} (h : Ready Γ T)
include h

theorem row (x : ∀ i, (T i).a.X) (hx : Num Γ (fun i => ((T i).a.e (x i)).val)) :
    PermList Γ (fun i => ((T i).row (x i)).map (T i).a.act) := by
  let v := fun i => (T i).a
  let l := fun i => (v i).D.points
  let k := fun i => (l i).length
  let b := fun z : Σ i, Fin (k i) => v z.1
  let y := fun z : Σ i, Fin (k i) => (l z.1).get z.2
  have hy := Pointwise.get_num b (fun z => l z.1) Sigma.snd
    ((Pointwise.all_points v h.degree).liftFin k) (Num.finIndex Γ k)
  have trial := (h.lift k).trial (fun z => x z.1) y (hx.liftFin k) hy
  apply Word.congr (Probe.collect (l := l) (fun i p =>
    ((T i).attempt (x i) p).toList.map (v i).act)
    (Probe.points_length v h.degree) trial)
  intro i
  simp only [Test.row,List.filterMap_eq_flatMap_toList,List.map_flatMap,l,v]

theorem choices : PermList Γ (fun i => (T i).choices.map (T i).a.act) := by
  let v := fun i => (T i).a
  let l := fun i => (v i).D.points
  let k := fun i => (l i).length
  let b := fun z : Σ i, Fin (k i) => v z.1
  let x := fun z : Σ i, Fin (k i) => (l z.1).get z.2
  have hx := Pointwise.get_num b (fun z => l z.1) Sigma.snd
    ((Pointwise.all_points v h.degree).liftFin k) (Num.finIndex Γ k)
  apply Word.congr (Probe.collect (l := l) (fun i p =>
    ((T i).row p).map (v i).act) (Probe.points_length v h.degree) ((h.lift k).row x hx))
  intro i
  simp only [Test.choices,List.map_flatMap,l,v]

end Ready

end GI.LogSquared.InnerRAM
end
