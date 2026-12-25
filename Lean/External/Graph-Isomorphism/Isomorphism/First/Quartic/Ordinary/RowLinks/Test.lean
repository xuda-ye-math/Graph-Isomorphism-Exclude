module

public import Isomorphism.First.Quartic.Ordinary.RowWeight.Residual
public import Isomorphism.First.Quartic.Ordinary.RowWeight.Slot
public import GIMachine.First.Atom.Grow.Closure
public import GIReduce.Bound.Height.Supported.Generate

@[expose] public section

/-!
# Detecting linked rows by sifting commutators

The inner comparison tests every ordered commutator of the retained
first list with the retained second list and its null generators. They
must all lie in the null subgroup of the first row. This is exactly
one subgroup inclusion in the faithful action of the top kernel.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Faithful GI.Faithful.Linked GI.Height.Alignment

variable (p : Panel) (b : Fin p.k → Bool) (l k : Fin p.k → List p.x.P.top.ker)

theorem below_iff (a c : Fin p.k) (ha : listGroup (k a) = p.x.P.original.null a) :
    listGroup (NormalList.commutators (Copies.keep (P := p.x.P) b l a)
        (Copies.keep (P := p.x.P) b l c ++ k c)) ≤ listGroup (k a) ↔
      Copies.below p.x.P b l k a c = true := by
  rw [ha,Copies.below,List.all_eq_true]
  simp only [Copies.centralizes,List.all_eq_true,Copies.fixes_iff]
  change Subgroup.closure _ ≤ _ ↔ _
  erw [Subgroup.closure_le]
  constructor
  · intro h x hx y hy
    exact h (List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
  intro h z hz
  obtain ⟨y,hy,hu⟩ := List.mem_flatMap.mp (show z ∈ NormalList.commutators _ _ from hz)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  exact h x hx y hy

theorem selected_iff (a : Fin p.k) :
    (∀ c, ¬ Copies.below p.x.P b l k a c = true) ↔
      Copies.select p.x.P b l k (List.finRange p.k) a = true := by
  simp [Copies.select,List.all_eq_true]

variable {α : Type} {Γ : Formula.Context α} (p : α → Panel)
    [∀ i, DecidableEq (p i).G]
    (b : ∀ i, Fin (p i).k → Bool)
    (l k : ∀ i, Fin (p i).k → List (p i).x.P.top.ker)
    (a c : ∀ i, Fin (p i).k)

theorem below (hn : Num Γ (fun i => (p i).m))
    (ha : ∀ i, listGroup (k i (a i)) = (p i).x.P.original.null (a i))
    (hla : Shown Γ (fun i => (p i).onKernel)
      (fun i => Copies.keep (P := (p i).x.P) (b i) (l i) (a i)))
    (hlc : Shown Γ (fun i => (p i).onKernel)
      (fun i => Copies.keep (P := (p i).x.P) (b i) (l i) (c i)))
    (hka : Shown Γ (fun i => (p i).onKernel) (fun i => k i (a i)))
    (hkc : Shown Γ (fun i => (p i).onKernel) (fun i => k i (c i))) :
    Num Γ (fun i => bit (Copies.below (p i).x.P (b i) (l i) (k i) (a i) (c i) = true)) := by
  apply ((hla.commutators (hlc.append hkc) hn).included hka hn).congr
  intro i
  rw [← List.map_append,← Atom.Grow.commutators_map,listGroup_map,listGroup_map,
    Subgroup.map_le_map_iff_of_injective (p i).onKernel.faithful]
  exact congrArg bit (propext ((p i).below_iff (b i) (l i) (k i) (a i) (c i) (ha i)))

end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

