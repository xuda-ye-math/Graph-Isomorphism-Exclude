module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Data
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Intersection
public import GIMachine.First.Quartic.Radical.Rows

@[expose] public section

/-!
# Row labels and stabilizers

A failed transport uses the identity as the default representative.
Consequently no transitivity hypothesis is required by the reader.
Transport from a row to itself always succeeds. Its first component
is the ordered Schreier list, before compression.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Tables.Label.Orbit

namespace Rows

variable {α : Type} {Γ : Context α} {d s n : α → ℕ}
    {H : α → Type} [∀ i, Group (H i)]
    (R : ∀ i, Numbered (d i) (s i) (H i))
    (τ : ∀ i, RightAction (H i) (Fin (n i))) (a b : ∀ i, Fin (n i))
    (hs : Num Γ s) (hn : Num Γ n)
    (h : Scan.Batch Γ (fun i => (R i).gens.map ((R i).action.prod (τ i).toPerm)))
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))

include hs hn h ha hb in
theorem transport :
    Word Γ (fun i => Pullback.reply (R i).action (transporter (R i) (τ i) (a i) (b i))) := by
  let P := fun i => (R i).gens.map ((R i).action.prod (τ i).toPerm)
  have header : Word Γ (fun i => Request.header (P i)) := hs.put.append (hn.put.append h)
  have req : Word Γ (fun i => Align.request (P i) (a i) (b i)) :=
    header.append ((ha.add (Num.const _ 1)).put.append (hb.add (Num.const _ 1)).put)
  apply (Align.transport_word (ps := P) (i := a) (j := b) req).congr
  intro i
  unfold P
  rw [Align.reply,Align.projected]
  rfl

include hs hn h ha hb in
theorem name :
    Scan.Table Γ (fun i => (R i).action (label (τ i) (R i).gens (a i) (b i))) := by
  let u := fun i => transporter (R i) (τ i) (a i) (b i)
  have c := Pullback.content (fun i => (R i).action) u hs (transport R τ a b hs hn h ha hb)
  have t := (Pullback.parts (fun i => (R i).action) (fun i => (u i).getD ⟨[],1⟩) hs c).2
  apply Word.congr t
  intro i
  dsimp only [u,transporter,label]
  cases (Sift.orbitReps (τ i) (a i) (R i).gens).find?
    (fun g => decide ((τ i).act (a i) g = b i)) <;> rfl

include hs hn h ha in
theorem side :
    Word Γ (fun i => First.Quartic.Restriction.side (R i)
      (Label.Orbit.side (τ i) (R i).gens (a i))) := by
  let m := fun i => (List.finRange (n i)).length
  have hm : Num Γ m := hn.congr (fun _ => List.length_finRange.symm)
  apply Atom.Probe.mapTables (l := fun i => List.finRange (n i))
    (fun i j => (R i).action (label (τ i) (R i).gens (a i) j)) hm
  let j := fun z : Σ i, Fin (m i) => (List.finRange (n z.1)).get z.2
  have hj : Num (Γ.bindFin m) (fun z => (j z).val) := by
    apply (Num.finIndex Γ m).congr
    intro z
    simp only [j,List.get_eq_getElem,List.getElem_finRange]
    rfl
  exact name (Γ := Γ.bindFin m) (fun z => R z.1) (fun z => τ z.1) (fun z => a z.1)
    j (hs.liftFin m) (hn.liftFin m) (h.liftFin m) (ha.liftFin m) hj

end Rows

end GI.Quartic.TableRAM.Primitive.Labelled

