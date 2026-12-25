module

public import GIE.Columns.Shift
public import GIMachine.Quartic.Affine.Labels.Radix
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-! # Decoding pairs, quadruples and the extra constant coordinate -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

section
variable {j : ∀ i, Fin (m i * n i)}

theorem digits (hn : Num Γ n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((j i).divNat).val) ∧ Num Γ (fun i => ((j i).modNat).val) :=
  ⟨Atom.Prime.divide hj hn,Radix.mod hj hn⟩

theorem pair_digits {x : ∀ i, Fin ((u i + 1) * (u i + 1))}
    (hu : Num Γ u) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => ((finSuccEquiv (u i)).symm ((pairIndex (u i)).symm (x i)).1).val) ∧
    Num Γ (fun i => ((finSuccEquiv (u i)).symm ((pairIndex (u i)).symm (x i)).2).val) := by
  simp only [pairIndex,Equiv.symm_trans_apply,Equiv.prodCongr_symm,Equiv.symm_symm,
    Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.symm_apply_apply]
  exact digits (j := x) (hu.add (Num.const _ 1)) hx

theorem four_digits {x : ∀ i, Fin ((n i*n i) * (n i*n i))}
    (hn : Num Γ n) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => (((fourIndex (n i)).symm (x i)).1.1).val) ∧
    Num Γ (fun i => (((fourIndex (n i)).symm (x i)).1.2).val) ∧
    Num Γ (fun i => (((fourIndex (n i)).symm (x i)).2.1).val) ∧
    Num Γ (fun i => (((fourIndex (n i)).symm (x i)).2.2).val) := by
  obtain ⟨a,b⟩ := digits (j := x) (hn.mul hn) hx
  obtain ⟨c,d⟩ := digits (j := fun i => (x i).divNat) hn a
  exact ⟨c,d,digits (j := fun i => (x i).modNat) hn b⟩

end

theorem first_name {t : ∀ i, Option (Fin (u i))} (hu : Num Γ u)
    (ht : Num Γ (fun i => ((finSuccEquiv (u i)).symm (t i)).val)) :
    SetWord Γ (fun i => Transport.first (t i)) := by
  apply SetWord.make hu
  apply (bit_eq_num ((Num.finIndex Γ u).add (Num.const _ 1)) (ht.liftFin u)).congr
  intro z
  apply congrArg bit
  cases t z.1 <;> simp [Transport.first,Fin.val_inj]

end GIE.Columns
