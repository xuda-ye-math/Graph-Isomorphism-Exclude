module

public import Isomorphism.LogSquared.QuotientRAM.Maps
public import GIMachine.First.Quartic.Projection.Wide.Paired

@[expose] public section

/-! # Correlated lists on the disjoint union of two permutation domains -/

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

open GI.RAM.First.Atom GI.RAM.First.Atom.General.Paired

namespace Pairing

variable {α : Type} {Γ : Context α} (v w : α → Atom.View)
    {B : α → Type} (l : ∀ i, List (B i))
    (f : ∀ i, B i → (v i).G) (g : ∀ i, B i → (w i).G)

theorem join
    (hn : Num Γ (fun i => (v i).n)) (hm : Num Γ (fun i => (w i).n))
    (hf : PermList Γ (fun i => (l i).map (fun x => (v i).act (f i x))))
    (hg : PermList Γ (fun i => (l i).map (fun x => (w i).act (g i x)))) :
    PermList Γ (fun i => (l i).map (fun x =>
      (Atom.General.Paired.view (v i) (w i)).act (f i x,g i x))) :=
  Pointwise.join_list l (fun i x => (v i).act (f i x))
    (fun i x => (Atom.General.Paired.view (v i) (w i)).act (f i x,g i x))
    (fun i x => (w i).act (g i x)) hn hm hf hg
    (fun i x => left (v i) (w i) (f i x,g i x))
    (fun i x => right (v i) (w i) (f i x,g i x))

theorem units (hn : Num Γ (fun i => (v i).n)) (hl : Num Γ (fun i => (l i).length)) :
    PermList Γ (fun i => (l i).map (fun _ => (v i).act 1)) := by
  refine Probe.mapTables (l := l) (fun i _ => (v i).act 1) hl ?_
  apply Word.congr (Scan.Table.identity (hn.liftFin _))
  intro i
  simp only [map_one]

theorem tagged {k : α → ℕ} (a b : ∀ i, Fin (k i))
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (hn : Num Γ (fun i => (v i).n))
    (hf : PermList Γ (fun i => (l i).map (fun x => (v i).act (f i x)))) :
    PermList Γ (fun i => (l i).map
      (fun x => (v i).act (if a i = b i then f i x else 1))) := by
  have size := Probe.count (l := l) (f := fun i x => (v i).act (f i x)) hf
  apply Word.congr (Word.iteEq ha hb hf (units v l hn size))
  intro i
  by_cases h : a i = b i
  · simp only [h,ite_true]
  · simp only [Fin.val_inj, h,ite_false]

end Pairing

end GI.LogSquared.QuotientChief
end
