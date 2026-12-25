module

public import GIE.Transport.Action
public import GIE.Machine.Records
public import GIMachine.First.Quartic.LabelScheme.Domains
public import GIMachine.Quartic.Field.Fin

@[expose] public section

/-! # A column name is an ordered set of positions -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

theorem disjunction {P Q : α → Prop} (a : Num Γ (fun i => bit (P i)))
    (b : Num Γ (fun i => bit (Q i))) : Num Γ (fun i => bit (P i ∨ Q i)) :=
  (bit_not (bit_and (bit_not a) (bit_not b))).congr fun _ => congrArg bit (by simp [imp_iff_not_or])

variable {s t : ∀ i, Finset (Fin (u i))}

theorem single {x : ∀ i, Fin (u i)} (hu : Num Γ u) (hx : Num Γ (fun i => (x i).val)) :
    SetWord Γ (fun i => {x i}) := by
  apply SetWord.make hu
  exact (bit_eq_num (Num.finIndex Γ u) (hx.liftFin u)).congr fun i =>
    congrArg bit (propext (Fin.val_inj.trans Finset.mem_singleton.symm))

theorem empty (hu : Num Γ u) : SetWord Γ (fun i => (∅ : Finset (Fin (u i)))) :=
  SetWord.make hu ((Num.const _ 0).congr fun _ => (bit_false (Finset.notMem_empty _)).symm)

theorem join (hu : Num Γ u) (a : SetWord Γ s) (b : SetWord Γ t) :
    SetWord Γ (fun i => s i ∪ t i) := by
  have h := Num.finIndex Γ u
  exact SetWord.make hu ((disjunction ((a.liftFin u).mem Sigma.snd h)
    ((b.liftFin u).mem Sigma.snd h)).congr fun _ => congrArg bit
      (propext Finset.mem_union.symm))

theorem sub (hu : Num Γ u) (a : SetWord Γ s) (b : SetWord Γ t) :
    Num Γ (fun i => bit (s i ⊆ t i)) := by
  have h := Num.finIndex Γ u
  have test := disjunction (bit_not ((a.liftFin u).mem Sigma.snd h))
    ((b.liftFin u).mem Sigma.snd h)
  apply (bit_forall (q := fun i x => x ∉ s i ∨ x ∈ t i) hu test).congr
  intro i
  exact congrArg bit (propext (by simp only [← imp_iff_not_or]; rfl))

theorem push_word {g : ∀ i, Equiv.Perm (Fin (u i))} (hu : Num Γ u)
    (hg : Scan.Table Γ g) (a : SetWord Γ s) : SetWord Γ (fun i => push (g i) (s i)) := by
  apply SetWord.make hu
  have v := ((hg.inv hu).liftFin u).apply (j := Sigma.snd) (Num.finIndex Γ u)
  apply ((a.liftFin u).mem (fun z => (g z.1)⁻¹ z.2) v).congr
  intro i
  apply congrArg bit
  rw [push,Finset.mem_map]
  apply propext
  constructor
  · exact fun h => ⟨_,h,Equiv.apply_symm_apply _ _⟩
  · rintro ⟨x,hx,he⟩
    rw [← he]
    simpa using hx

theorem evaluate_one [∀ i, Fact (p i).Prime] (hp : Num Γ p) (hu : Num Γ u)
    (a : SetWord Γ s) (b : SetWord Γ t) :
    Coeff Γ (fun i => indicator (ZMod (p i)) (s i) (t i)) :=
  (Coeff.iteEq (sub hu a b) (Num.const Γ 1) (Coeff.one hp) (Coeff.zero Γ p)).congr
    fun _ => by simp only [bit_eq,indicator]

end GIE.Columns
