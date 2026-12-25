module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Cutoff
public import GIMachine.First.Quartic.LabelScheme.Matches

@[expose] public section

/-!
# Reading an arbitrary coset in a point stabilizer

The repeated functional restriction of a rectangle need not carry
a proof that every stored coset already lies in this stabilizer.
The prescribed inverse sends an element fixing the point to itself
and every other element to the identity. Compute this branch for
each entry, preserving order and multiplicity.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

namespace Clip

variable {α : Type} {Γ : Context α} {d s n : α → ℕ}
    {H : α → Type} [∀ i, Group (H i)]
    {R : ∀ i, Numbered (d i) (s i) (H i)}
    {σ : ∀ i, RightAction (H i) (Fin (n i))}
    (k : LabelScheme.Actions Γ R σ)
    (a : ∀ i, Fin (n i)) (ha : Num Γ (fun i => (a i).val))

abbrev fixed (i : α) := Scope.stabilizer (R i) (σ i) (a i)

include k ha

theorem element (g : ∀ i, H i) (hg : Scan.Table Γ (fun i => (R i).action (g i))) :
    Scan.Table Γ (fun i => (fixed (R := R) (σ := σ) a i).base.action
      ((fixed (R := R) (σ := σ) a i).back (g i))) := by
  apply Word.congr (Word.iteEq (k.move g hg a ha) ha hg (Scan.Table.identity k.size))
  intro i
  change (if ((σ i).act (a i) (g i)).val = (a i).val
    then (Codec.permutation (s i)).put ((R i).action (g i))
    else (Codec.permutation (s i)).put 1) =
    (Codec.permutation (s i)).put ((R i).action
      (if h : (σ i).act (a i) (g i) = a i then
        (⟨g i,h⟩ : (σ i).stabilizer (a i)) else 1).val)
  by_cases e : (σ i).act (a i) (g i) = a i
  · rw [ite_eq_left (congrArg Fin.val e),dite_eq_left e]
  rw [ite_eq_right (mt Fin.ext e),dite_eq_right e]
  simp

theorem many (l : ∀ i, List (H i)) (hl : PermList Γ (fun i => (l i).map (R i).action)) :
    PermList Γ (fun i => (l i).map (fun g =>
      (fixed (R := R) (σ := σ) a i).base.action ((fixed (R := R) (σ := σ) a i).back g))) := by
  let m := fun i => (l i).length
  have hm : Num Γ m := hl.count.congr (fun i => List.length_map _)
  let j := fun z : Σ i, Fin (m i) => (Fin.cast (List.length_map (f := ⇑(R z.1).action)).symm z.2)
  have e : Scan.Table (Γ.bindFin m) (fun z => (R z.1).action ((l z.1).get z.2)) := by
    apply Word.congr ((hl.liftFin m).get (k.size.liftFin m) (i := j) (Num.finIndex Γ m))
    intro z
    simp only [j,List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  apply Atom.Probe.mapTables (l := l) _ hm
  exact element (k.liftFin m) (fun z => a z.1) (ha.liftFin m)
    (fun z => (l z.1).get z.2) e

theorem coset (z : ∀ i, GeneratorCoset (H i))
    (h : Word Γ (fun i => Pullback.coset (R i).action (z i))) :
    Word Γ (fun i => Pullback.coset (fixed (R := R) (σ := σ) a i).base.action
      ((z i).lift (fixed (R := R) (σ := σ) a i).back [])) := by
  obtain ⟨list,rep⟩ := Pullback.parts (fun i => (R i).action) z k.size h
  have l := many k a ha (fun i => (z i).generators) list
  have r := element k a ha (fun i => (z i).rep) rep
  apply (Word.append l r).congr
  intro i
  simp only [Pullback.coset,Payload.cosetCodec,Codec.pair,Codec.via,GeneratorCoset.project,
    GeneratorCoset.lift,List.append_nil,List.map_map,Function.comp_def]

theorem reply (z : ∀ i, Answer (H i)) (h : Word Γ (fun i => Pullback.reply (R i).action (z i))) :
    Word Γ (fun i => Pullback.reply (fixed (R := R) (σ := σ) a i).base.action
      ((fixed (R := R) (σ := σ) a i).read (z i))) := by
  have body := Pullback.content (fun i => (R i).action) z k.size h
  have c := coset k a ha (fun i => (z i).getD ⟨[],1⟩) body
  apply (h.iteTop ((Word.bit _ true).append c) (Word.bit _ false)).congr
  intro i
  cases z i <;> rfl

end Clip

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

