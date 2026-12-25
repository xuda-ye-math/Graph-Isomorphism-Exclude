module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Correction

@[expose] public section

/-!
# Ordered lists of images and successful choices

All positional statements retain duplicate entries. Equality of
the mapped lists suffices for recovering the chosen result at a
position even when the two source index types differ.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open First.Image

section

variable {X Y : Type*} {l : List X} {r : List Y} {f : X → Option Y}

theorem choice_length (h : l.map f = r.map some) : r.length = l.length :=
  (List.length_map (f := some) (as := r)).symm.trans
    ((congrArg List.length h.symm).trans (List.length_map _))

theorem choice_at (h : l.map f = r.map some) (j : Fin r.length) :
    f (l.get (j.cast (choice_length h))) = some (r.get j) := by
  have e := congrArg (fun t => t[j.val]?) h
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem
    (show j.val < l.length from j.isLt.trans_eq (choice_length h)),
    List.getElem?_eq_getElem j.isLt] at e
  exact Option.some.inj e

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {X : α → Type} {l : ∀ i, List (X i)}

theorem allFin {k : α → ℕ} {P : ∀ i, Fin (k i) → Prop} (hk : Num Γ k)
    (h : Num (Γ.bindFin k) (fun z => bit (P z.1 z.2))) :
    Num Γ (fun i => bit (∀ j, P i j)) :=
  (noneFin (p := fun i j => ¬ P i j) hk (bit_not h)).congr fun i => by simp only [not_not]

theorem list_map {f : ∀ i, X i → V i}
    (hl : Num Γ (fun i => (l i).length))
    (h : Word (Γ.bindFin fun i => (l i).length)
      (fun z => vector (b z.1) (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun i => matrix (b i) ((l i).map (f i))) :=
  Elimination.map_rows (p := p) (V := V) (l := l)
    (cs := fun i => (axes (b i)).tests) f hl h

theorem list_rows {r : ∀ i, List (V i)} (hr : Num Γ (fun i => (r i).length))
    (h : Word (Γ.bindFin fun i => (r i).length)
      (fun z => vector (b z.1) ((r z.1).get z.2))) :
    Word Γ (fun i => matrix (b i) (r i)) :=
  restore (Archive.visible hr h)

theorem Shown.image (h : Shown Γ b) (f : ∀ i, X i → V i)
    (hl : Word Γ (fun i => matrix (b i) ((l i).map (f i))))
    (j : ∀ i, Fin (l i).length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (b i) (f i ((l i).get (j i)))) := by
  let k := fun i => (j i).cast (List.length_map (f := f i) (as := l i)).symm
  apply (h.get (l := fun i => (l i).map (f i)) hl k hj).congr
  intro i
  simp only [k,List.get_eq_getElem,List.getElem_map,Fin.val_cast]

theorem Shown.entries (h : Shown Γ b) {r : ∀ i, List (V i)}
    (hr : Word Γ (fun i => matrix (b i) (r i))) :
    Word (Γ.bindFin fun i => (r i).length) (fun z => vector (b z.1) ((r z.1).get z.2)) :=
  Elimination.all_rows h.width hr

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
