module

public import GIE.Columns.Compact

@[expose] public section

/-! # Writing all the entries of a vector or a list in a numbered basis -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

variable [∀ i, Fact (p i).Prime]
  {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
  (s : ∀ i, Space (ZMod (p i)) (V i))

theorem write_row (x : ∀ i, V i) (hn : Num Γ (fun i => (s i).n))
    (h : Coeff (Γ.bindFin fun i => (s i).n) (fun z => (s z.1).encode (x z.1) z.2)) :
    Word Γ (fun i => Elimination.row (s i).coords.tests (x i)) := by
  let w i := (s i).coords.tests.length
  let f := fun z : Σ i, Fin (w i) => (⟨z.1,Fin.cast (s z.1).width z.2⟩ : Σ i, Fin (s i).n)
  have b := h.pull (Δ := Γ.bindFin w) f id (fun _ _ => rfl)
  refine Coeff.write_vector (cs := fun i => (s i).coords.tests)
    (v := fun i c => c (x i)) (hn.congr fun i => (s i).width.symm) (b.congr ?_)
  intro z
  rw [← Space.coord]
  congr 1
  simp [Space.coords,Coordinates.fromBasis,f]
  rfl

theorem write_list (x : ∀ i, Fin (m i) → V i) (hm : Num Γ m)
    (h : Word (Γ.bindFin m) (fun z => Elimination.row (s z.1).coords.tests (x z.1 z.2))) :
    Word Γ (fun i => Elimination.rows (s i).coords.tests ((List.finRange (m i)).map (x i))) := by
  let n i := (List.finRange (m i)).length
  let f := fun z : Σ i, Fin (n i) => (⟨z.1,Fin.cast List.length_finRange z.2⟩ : Σ i, Fin (m i))
  have b := h.pull (Δ := Γ.bindFin n) f id (fun _ _ => rfl)
  refine Elimination.map_rows (V := V) (p := p) (I := fun i => Fin (m i))
    (cs := fun i => (s i).coords.tests) (l := fun i => List.finRange (m i))
    x (Coeff.fin_length hm) (b.congr ?_)
  intro z
  simp [f]

theorem write_basis (x : ∀ i, Fin (s i).n → V i)
    (hn : Num Γ (fun i => (s i).n))
    (h : Coeff ((Γ.bindFin fun i => (s i).n).bindFin fun z => (s z.1).n)
      (fun z => (s z.1.1).encode (x z.1.1 z.1.2) z.2)) :
    Word Γ (fun i => Elimination.rows (s i).coords.tests ((List.finRange (s i).n).map (x i))) := by
  apply write_list s x hn
  have y := write_row (Γ := Γ.bindFin fun i => (s i).n) (V := fun z => V z.1) (p := fun z => p z.1) (fun z => s z.1)
    (fun z => x z.1 z.2) (hn.liftFin fun i => (s i).n) h
  exact y

end GIE.Columns
