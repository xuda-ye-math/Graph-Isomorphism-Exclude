module

public import GIMachine.Quartic.Affine.Spectral.Table
public import GIMachine.Quartic.Affine.Norm.Find
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Profiles

@[expose] public section

/-!
# Ordered search for the isotropic plane

The two output digits come from the very same first admissible pair
in the list of the semantic algorithm.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

open GI.Vector.Coordinates.Decompose.Effective
open First.Image
open First.Quartic.LabelScheme (bit_eq_num bit_forall)
open GI.Vector.Coordinates.Isotropic Spectrum

variable {α : Type} {Γ : Context α} {r : α → ℕ}

theorem At.range {a : α → ℕ} (h : At Γ (fun i => List.range (r i)) a) : Num Γ a := by
  obtain ⟨j,hj,e⟩ := h
  exact hj.congr fun i => by simpa using e i

variable [∀ i, Fact (r i).Prime]

theorem admissible_num (hr : Num Γ r) {z : α → ℕ × ℕ}
    (hx : Num Γ (fun i => (z i).1)) (hy : Num Γ (fun i => (z i).2)) :
    Num Γ (fun i => bit (admissible (r i) (z i) = true)) := by
  have a := Coeff.cast hx hr
  have b := Coeff.cast hy hr
  have sum := (a.mul a hr).add (b.mul b hr) hr
  apply (bit_eq_num sum.num ((Coeff.one hr).neg hr).num).congr
  intro i
  simp only [admissible,sq,decide_eq_true_eq,(ZMod.val_injective (r i)).eq_iff]

theorem residue_digits (hr : Num Γ r) :
    Coeff Γ (fun i => (residues (r i)).1) ∧ Coeff Γ (fun i => (residues (r i)).2) := by
  let l := fun i => pairs (r i)
  let m := fun i => (l i).length
  let z := fun w : Σ i, Fin (m i) => (l w.1).get w.2
  have hlen : Num Γ (fun i => (List.range (r i)).length) :=
    hr.congr fun _ => List.length_range.symm
  have hm : Num Γ m := productLength hlen hlen
  have h : At (Γ.bindFin m) (fun w => l w.1) z :=
    ⟨Sigma.snd,Num.finIndex Γ m,fun _ => rfl⟩
  obtain ⟨a,b⟩ := At.parts (Γ := Γ.bindFin m) (xs := fun w => List.range (r w.1))
    (ys := fun w => List.range (r w.1)) h (hlen.liftFin m)
  have ok := admissible_num (z := z) (hr.liftFin m) a.range b.range
  let pred := fun i => admissible (r i)
  let result := fun i => ((l i).find? (pred i)).getD (0,0)
  have x : Num Γ (fun i => (result i).1) := Norm.findEncoded l pred (fun _ p => ones p.1)
    (fun _ => (0,0)) (Word.const Γ []) hm a.range.ones ok
  have y : Num Γ (fun i => (result i).2) := Norm.findEncoded l pred (fun _ p => ones p.2)
    (fun _ => (0,0)) (Word.const Γ []) hm b.range.ones ok
  exact ⟨Coeff.cast x hr,Coeff.cast y hr⟩

structure Exponents (Γ : Context α) (z : α → Profile) : Prop where
  a : Num Γ (fun i => (z i).a)
  b : Num Γ (fun i => (z i).b)
  c : Num Γ (fun i => (z i).c)
  d : Num Γ (fun i => (z i).d)

theorem plane (hr : Num Γ r) :
    Exponents Γ (fun i => (Spectrum.plane (r i)).1) ∧
    Exponents Γ (fun i => (Spectrum.plane (r i)).2) := by
  obtain ⟨x,y⟩ := residue_digits hr
  exact ⟨⟨Num.const _ 1,Num.const _ 0,x.num,(y.neg hr).num⟩,
    ⟨Num.const _ 0,Num.const _ 1,y.num,x.num⟩⟩

end GI.RAM.Quartic.Spectral

