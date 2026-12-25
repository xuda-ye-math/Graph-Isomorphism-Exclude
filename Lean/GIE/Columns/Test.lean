module

public import GIE.Columns.Array

@[expose] public section

/-! # A rank test on the square matrix of retained columns -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

def standard (K : Type) [Field K] (n : ℕ) : Space K (Fin n → K) :=
  ⟨n,LinearEquiv.refl K _⟩

theorem full {K : Type} [Field K] {d : ℕ} (B : Matrix (Fin d) (Fin d) K) :
    d = Module.finrank K (rowSpan K ((List.finRange d).map B.col)) ↔ IsUnit B := by
  rw [← Matrix.linearIndependent_col_iff_isUnit, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank,rowSpan,← List.ofFn_eq_map]
  have h : {x | x ∈ List.ofFn B.col} = Set.range B.col :=
    Set.ext fun _ => List.mem_ofFn
  rw [h]

variable [∀ i, Fact (p i).Prime]

theorem unit_bit (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (ZMod (p i)))
    (hp : Num Γ p) (hm : Num Γ m)
    (h : Coeff ((Γ.bindFin m).bindFin fun z => m z.1)
      (fun z => B z.1.1 z.2 z.1.2)) :
    Num Γ (fun i => bit (IsUnit (B i))) := by
  let c i := standard (ZMod (p i)) (m i)
  have w := write_basis (p := p) (V := fun i => Fin (m i) → ZMod (p i))
    c (fun i => (B i).col) hm h
  have d := Elimination.dimension (V := fun i => Fin (m i) → ZMod (p i)) (p := p)
    (fun i => (List.finRange (m i)).map (B i).col) (fun i => (c i).coords)
    hp (hm.congr fun i => (c i).width.symm) w
  exact (bit_eq_num hm d).congr fun i => congrArg bit (propext (full (B i)))

open scoped Matrix

theorem gram_bit {A : ∀ i, Support (u i)} {l : ∀ i, List (Name (u i))}
    (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A) (hl : Written Γ l) :
    Num Γ (fun i => bit (let C := evaluate (ZMod (p i)) (A i).family (l i)
      IsUnit (Cᵀ * C))) := by
  let n i := (l i).length
  let k := fun z : Σ i, Fin (n i) => n z.1
  let C := fun i => evaluate (ZMod (p i)) (A i).family (l i)
  apply unit_bit (m := n) (fun i => (C i)ᵀ * C i) hp hl.count
  have cols := join ((hu.liftFin n).liftFin k) (read_entries (hl.liftFin n))
    ((read_entries hl).liftFin k)
  have b := moment_entry (A := fun z => A z.1.1) ((hp.liftFin n).liftFin k)
    ((hu.liftFin n).liftFin k) ((ha.liftFin n).liftFin k) cols
  exact b.congr fun z => (gram (ZMod (p z.1.1)) (A z.1.1).family (l z.1.1).get z.2 z.1.2).symm

theorem pass_bit {A : ∀ i, Support (u i)}
    (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A) (hm : Num Γ m) :
    Num Γ (fun i => bit (passes (ZMod (p i)) (A i).family (List.finRange (u i)) (m i))) :=
  gram_bit hp hu (A := A) ha (trimmed hp hu (A := A) ha hm)

end GIE.Columns
