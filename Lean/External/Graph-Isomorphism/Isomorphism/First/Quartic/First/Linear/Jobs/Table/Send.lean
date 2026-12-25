module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Reply
public import Isomorphism.First.Alternative.Short.Read.Write

@[expose] public section

/-!
# Sending a numbered wreath question

This is the reverse change of coordinates to the one on replies.
A generator of either coset gives one row in each packet. Both copies
of its permutation of the blocks are kept, including for an empty base.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Faithful.Ordinary.Table

variable {α : Type} {Γ : Context α}

theorem writeRows {A : α → Type} {s q : α → ℕ}
    (l : ∀ i, List (A i)) (f : ∀ i, A i → Faithful.Row (s i) (q i))
    (z : ∀ i, Faithful.Row (s i) (q i))
    (count : Num Γ (fun i => (l i).length))
    (each : ShortRead.Row (Γ.bindFin fun i => (l i).length)
      (fun v => f v.1 ((l v.1).get v.2)))
    (last : ShortRead.Row Γ z) :
    ShortRead.Rows Γ (fun i => ((l i).map (f i),z i)) := by
  refine ⟨count.congr (fun i => (List.length_map _).symm),?_,last⟩
  let n := fun i => ((l i).map (f i)).length
  let j := fun v : (i : α) × Fin (n i) =>
    (⟨v.1,v.2.cast (List.length_map _)⟩ : (i : α) × Fin (l i).length)
  have h := each.pull (Δ := Γ.bindFin n) j id (fun _ _ => rfl)
  simpa only [j,List.get_eq_getElem,List.getElem_map,Fin.val_cast] using h

variable {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (w : ∀ i, Question (d i) (G i))

theorem separate (sh : Shape Γ (fun i => request (R i) (w i)))
    (z : ∀ i, (w i).problem.Source)
    (hz : Scan.Table Γ (fun i => ((w i).problem.group (addAuxiliary (R i) (w i).extra)).action
      (z i))) :
    Scan.Table Γ (fun i => (request (R i) (w i)).onSource
      (forward (R i) (w i) (z i))) := by
  have h := rows (q := fun i => (w i).problem.q)
    (fun i => addAuxiliary (R i) (w i).extra) z (sh.top.add sh.small) sh.blocks hz
  let n := fun i => (w i).problem.q
  let p := fun v : (i : α) × Fin (n i) => (R v.1).action ((z v.1).base v.2).1
  let u := fun v : (i : α) × Fin (n i) => ((z v.1).base v.2).2.val
  obtain ⟨top,aux⟩ := halves (p := p) (q := u) (sh.top.liftFin n) (sh.small.liftFin n) h.base
  exact sh.pair (z := fun i => forward (R i) (w i) (z i)) ⟨h.outer,top⟩ ⟨h.outer,aux⟩

theorem separateCoset (sh : Shape Γ (fun i => request (R i) (w i)))
    (c : ∀ i, GeneratorCoset (w i).problem.Source)
    (hc : Word Γ (fun i => Pullback.coset
      ((w i).problem.group (addAuxiliary (R i) (w i).extra)).action (c i))) :
    Word Γ (fun i => Pullback.coset (request (R i) (w i)).onSource
      ((c i).project (forward (R i) (w i)))) := by
  let u := fun i => ((w i).problem.group (addAuxiliary (R i) (w i).extra)).action
  obtain ⟨gens,rep⟩ := Pullback.parts u c (sh.blocks.add (sh.blocks.mul (sh.top.add sh.small))) hc
  apply Word.append _ (separate R w sh (fun i => (c i).rep) rep)
  apply projectList (fun i => (c i).generators) (fun i => u i)
    (fun i => (request (R i) (w i)).onSource) (fun i => forward (R i) (w i))
    (sh.blocks.add (sh.blocks.mul (sh.top.add sh.small))) gens
  intro z h
  let k := fun i => (c i).generators.length
  exact separate (α := (i : α) × Fin (k i)) (Γ := Γ.bindFin k)
    (d := fun v => d v.1) (s := fun v => s v.1) (G := fun v => G v.1)
    (fun v => R v.1) (fun v => w v.1) (sh.liftFin k) z h

end GI.Quartic.TableRAM
