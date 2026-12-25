module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Restore
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Deck
public import Isomorphism.SingleExponential.Auxiliary.Operators.Collect

@[expose] public section

/-!
# Restoring a cell on the original letters

Read the destination row directly from the stored tail. Keep exactly
the matching branches, merge their translated outputs and conjugate
the resulting generators by the inverse source representative.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open First.Quartic.Inflation Affine.Mixed GI.Position.Batches GI.Position.BudgetTest

namespace PassiveRAM

variable {α : Type} {Γ : Formula.Context α} {s : α → ℕ}
    {G X : α → Type} [∀ i, Group (G i)] [∀ i, Group (X i)]
    (v : ∀ i, G i →* Perm (s i)) (f : ∀ i, X i →* G i)
    (l : ∀ i, List (G i)) (hl : PermList Γ (fun i => (l i).map (v i)))

include hl in
theorem branch (hs : Num Γ s) (t : ∀ i, G i) (ht : Scan.Table Γ (fun i => v i (t i)))
    (a : ∀ i, Option (GeneratorCoset (X i)))
    (ha : Word Γ (fun i => Solvable.reply ((v i).comp (f i)) (a i))) :
    Word Γ (fun i => Solvable.reply (v i) (Passive.branch (f i) (l i) (t i) (a i))) := by
  obtain ⟨gens,rep⟩ := Solvable.parts (fun i => (v i).comp (f i)) a hs ha
  apply (ha.iteTop ((Word.bit Γ true).append
    (Word.append (hl.append gens) (rep.mul ht hs))) (Word.bit Γ false)).congr
  intro i
  dsimp only
  cases a i with
  | none => rfl
  | some z =>
    simp only [Passive.branch,Solvable.reply,Solvable.generators,Solvable.representative,
      GeneratorCoset.project,Option.map_some,Option.getD_some,List.map_append,List.map_map,map_mul]
    rfl

variable {D : ∀ i, Deck (G i)} (d : CoverRAM.Display Γ v D)
    (tails : ∀ i, List (G i)) (ht : PermList Γ (fun i => (tails i).map (v i)))
    (k : ∀ i, (D i).Index) (hk : Num Γ (fun i => (k i).val))
    (r : ∀ i, Fin (tails i).length → Option (GeneratorCoset (X i)))
    (hr : Word (Γ.bindFin fun i => (tails i).length)
      (fun z => Solvable.reply ((v z.1).comp (f z.1)) (r z.1 z.2)))
include d hl ht hk hr

theorem collect :
    Word Γ (fun i => Solvable.reply (v i) (Passive.collect (f i) (l i) (D i)
      (tails i) (k i) (r i))) := by
  let n := fun i => (tails i).length
  let a := fun z : Σ i, Fin (n i) => (tails z.1).get z.2
  have hn := Atom.Probe.count (l := tails) (f := fun i => v i) ht
  have ta := Atom.Probe.entries (l := tails) (f := fun i => v i) ht d.degree
  have w := d.liftFin n
  have ok := w.equal (fun z => deckBase (D z.1)) (fun z => k z.1) a
    (Num.const _ 0) (hk.liftFin n) ta
  apply AnchorRAM.Moving.merge (n := n) v d.faithful (fun _ => groupMember)
    (fun _ => groupMember_spec) (fun i => Passive.packet (f i) (l i) (D i)
      (tails i) (k i) (r i)) d.degree hn
  apply branch (Γ := Γ.bindFin n) (s := fun z => s z.1) (X := fun z => X z.1)
    (G := fun z => G z.1) (fun z => v z.1) (fun z => f z.1) (fun z => l z.1)
    (hl.liftFin n) w.degree a ta
    (fun z => Passive.select (D z.1) (tails z.1) (k z.1) (r z.1) z.2)
  apply (Word.iteEq ok (Num.const _ 1) hr (Word.bit _ false)).congr
  intro z
  dsimp only [Passive.select]
  by_cases e : k z.1 = (D z.1).action.act (deckBase (D z.1)) (a z)
  · rw [ite_eq_left (bit_true e),ite_eq_left e.symm]
  rw [ite_eq_right (mt (bit_eq _).mp e),ite_eq_right (Ne.symm e)]
  rfl

theorem cell (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Solvable.reply (v i) (Passive.cell (f i) (l i) (D i)
      (tails i) (j i) (k i) (r i))) := by
  let a := fun i => (D i).rep (j i)
  let b := fun i => (MulAut.conj (a i)⁻¹).toMonoidHom
  have w := d.rep j hj
  have c : EqualizerRAM.Convert Γ v (fun i => (v i).comp (b i)) := by
    refine ⟨d.degree,?_⟩
    intro β Δ e t he g hg
    have hs := d.degree.pull e t he
    have hw := Word.pull w e t he
    apply Word.congr (((Scan.Table.inv hw hs).mul hg hs).mul hw hs)
    intro i
    simp [a,b]
  have r₀ := collect v f l hl d tails ht k hk r hr
  exact Solvable.shift v b (fun i => (a i)⁻¹) _ d.degree
    (Word.congr (w.inv d.degree) fun i => by dsimp only; rw [map_inv])
    (c.reply _ r₀)

end PassiveRAM

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
