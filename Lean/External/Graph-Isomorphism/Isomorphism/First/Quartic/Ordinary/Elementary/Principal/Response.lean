module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Response
public import Isomorphism.First.Alternative.Short.Pullback.Finish
public import GIReduce.Bound.Ordinary.Linked.Answer
public import GIMachine.First.Atom.Probe.Tables
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Reading and clipping projected replies

Use an empty list and the identity for the data portion of a negative
answer. Retain the success bit separately. Truncation reads the original
positions of the surviving generators and keeps the representative.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

open GI.RAM GI.RAM.Formula GI.Faithful GI.RAM.First GI.RAM.First.Image
open GI.RAM.ShortRead GI.Quartic.Large.Linear

variable {α : Type} {Γ : Formula.Context α} {G : α → Type} [∀ i, Group (G i)]
    {n k : α → ℕ} (f : ∀ i, G i →* Perm (n i))

theorem take (l : ∀ i, List (G i)) (hn : Num Γ n) (hk : Num Γ k)
    (hl : PermList Γ (fun i => (l i).map (f i))) :
    PermList Γ (fun i => ((l i).take (k i)).map (f i)) := by
  let xs := fun i => (l i).take (k i)
  let m := fun i => (xs i).length
  have h := Atom.Probe.count (l := l) (f := fun i => ⇑(f i)) hl
  have hm : Num Γ m := by
    apply (hk.iteLe h hk h).congr
    intro i
    simp only [m,xs,List.length_take]
    split
    · exact (min_eq_left ‹_›).symm
    · exact (min_eq_right (by omega)).symm
  let j : ∀ w : Σ i, Fin (m i), Fin (l w.1).length := fun w =>
    ⟨w.2.val,lt_of_lt_of_le w.2.isLt (List.length_take_le' _ _)⟩
  have hv := Atom.Probe.get (l := fun w : Σ i, Fin (m i) => l w.1)
    (f := fun w => ⇑(f w.1)) (hl.liftFin m) (hn.liftFin m) (i := j) (Num.finIndex Γ m)
  apply Atom.Probe.mapTables (l := xs) (fun i => ⇑(f i)) hm
  apply Word.congr hv
  intro w
  simp only [j,xs,List.get_eq_getElem,List.getElem_take]

variable (b : ∀ i, GI.Tables.Answer (G i)) (hn : Num Γ n)
    (hb : Word Γ (fun i => Jobs.response (f i) (b i)))

include hn hb

theorem parts :
    PermList Γ (fun i => ((b i).getD ⟨[],1⟩).generators.map (f i)) ∧
    Scan.Table Γ (fun i => f i ((b i).getD ⟨[],1⟩).rep) :=
  Pullback.parts f (fun i => (b i).getD ⟨[],1⟩) hn (Pullback.content f b hn hb)

theorem gens :
    PermList Γ (fun i => (((b i).map GeneratorCoset.generators).getD []).map (f i)) := by
  apply Word.congr (parts f b hn hb).1
  intro i
  dsimp only
  cases b i <;> rfl

theorem clip (hk : Num Γ k) :
    Word Γ (fun i => Jobs.response (f i) (Linked.Input.clip (k i) (b i))) := by
  obtain ⟨hl,hr⟩ := parts f b hn hb
  have hsq : Num Γ (fun i => k i ^ 2) := (hk.mul hk).congr (fun _ => (pow_two _).symm)
  have ht := take f (fun i => ((b i).getD ⟨[],1⟩).generators) hn hsq hl
  apply (hb.iteTop ((Word.bit Γ true).append (Word.append ht hr)) (Word.bit Γ false)).congr
  intro i
  dsimp only
  cases b i <;> rfl

theorem reduced {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    [∀ i, DecidableEq (G i)] (D : ∀ i, GI.Service.Domain (G i) (P i))
    (hf : ∀ i, Function.Injective (f i)) :
    PermList Γ (fun i =>
      ((D i).reduce (((b i).map GeneratorCoset.generators).getD [])).map (f i)) := by
  apply Word.congr ((gens f b hn hb).compressed hn)
  intro i
  exact congrArg (Codec.permutation _).list.put (Atom.Grow.reduce_map (D i) (f i) (hf i) _).symm

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

