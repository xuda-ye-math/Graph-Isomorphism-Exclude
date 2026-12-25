module

public import Isomorphism.SingleExponential.Auxiliary.Components.Motion
public import Isomorphism.SingleExponential.Auxiliary.Components.Chart

@[expose] public section

/-!
# The additional action from numbered addresses

Compute a moved row by testing its image against each stored pair.
The row addresses are distinct, so exactly one test contributes the
required index. Use inverse labels to encode the permutation of a
right action.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

theorem locate {α : Type} {Γ : Context α} {n : α → ℕ}
    (hn : Num Γ n) (j : ∀ i, Fin (n i))
    (h : Num (Γ.bindFin n) (fun z => bit (z.2 = j z.1))) :
    Num Γ (fun i => (j i).val) := by
  apply (Num.sumFin hn (f := fun i k => k.val * bit (k = j i))
    ((Num.finIndex Γ n).mul h)).congr
  intro i
  rw [Finset.sum_eq_single (j i)]
  · rw [bit_true rfl,mul_one]
  · exact fun k _ hk => by rw [bit_false hk,mul_zero]
  · simp

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
theorem Marked.congr {z t : ∀ i, (q i).Address} (u : Marked Γ q z)
    (e : ∀ i, z i = t i) : Marked Γ q t := funext e ▸ u

variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]
variable [∀ i, DecidableEq (W i)]
variable {o : ∀ i, (q i).Orbit}

structure Positions (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (o : ∀ i, (q i).Orbit) : Prop where
  rows : Num Γ (fun i => (o i).count)
  atRow : ∀ {β : Type} {Δ : Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ j : ∀ i, (o (g i)).Index, Num Δ (fun i => (j i).val) →
      Marked Δ (fun i => q (g i)) (fun i => (o (g i)).addr (j i))

namespace Positions

variable (l : Positions Γ q o)
include l

omit [∀ i, DecidableEq (G i)] in
theorem liftFin (n : α → ℕ) :
    Positions (Γ.bindFin n) (fun i => q i.1) (fun i => o i.1) where
  rows := l.rows.liftFin n
  atRow k := l.atRow (g := Sigma.fst ∘ _) ⟨k.port ∘ some,fun t i => k.value (some t) i⟩

omit [∀ i, DecidableEq (G i)] in
theorem number (j : ∀ i, (o i).Index) (u : Marked Γ q (fun i => (o i).addr (j i))) :
    Num Γ (fun i => (j i).val) := by
  let n := fun i => (o i).count
  have v := l.atRow (Δ := Γ.bindFin n) (g := Sigma.fst)
    ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ n)
  apply locate l.rows j
  exact (v.equal (u.liftFin n)).congr fun z =>
    congrArg bit (propext (o z.1).list.injective.eq_iff)

variable (h : Presented Γ q)
include h

theorem table (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Scan.Table Γ (fun i => (o i).action.toPerm (g i)) := by
  let n := fun i => (o i).count
  have v := l.atRow (Δ := Γ.bindFin n) (g := Sigma.fst)
    ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ n)
  have inv : Scan.Table Γ (fun i => (q i).u ((g i)⁻¹)) :=
    Word.congr (hg.inv h.degree) (fun i => by simp only [map_inv])
  have u := (h.liftFin n).move v (fun z => (g z.1)⁻¹) (inv.liftFin n)
  apply Scan.table l.rows
  apply (l.liftFin n).number (fun z => (o z.1).action.act z.2 ((g z.1)⁻¹))
  exact u.congr fun z => (o z.1).carries z.2 _

theorem chart : Chart Γ q o := by
  let n := fun i => (q i).gens.length
  have hl := Atom.Probe.count (l := fun i => (q i).gens) (f := fun i => (q i).u) h.labels
  have t := Atom.Probe.entries (l := fun i => (q i).gens) (f := fun i => (q i).u)
    h.labels h.degree
  refine ⟨l.rows,?_,l.atRow⟩
  exact Atom.Probe.mapTables (l := fun i => (q i).gens) (fun i => (o i).action.toPerm)
    hl ((l.liftFin n).table (h.liftFin n) (fun z => (q z.1).gens.get z.2) t)

end Positions
end GI.RAM.Auxiliary.SingleExponential.Components
