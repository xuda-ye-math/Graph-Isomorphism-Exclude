module

public import Isomorphism.LogSquared.ProjectionRAM.Product
public import GIMachine.First.Direct.Mask.Search

@[expose] public section

/-! # Building the diagonal string on the numbered Cartesian square -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Window
open GI.RAM.Quartic GI.RAM.ShortRead
namespace WindowCall
variable {v : ∀ i, Faithful.Input (d i)}


variable (h : Word Γ (fun i => (v i).payload.encode))

theorem marks (hn : Num Γ n) :
    Word Γ (fun i => List.ofFn (GI.Faithful.Window.diagonal (n := n i))) := by
  let m := fun i => n i*n i
  let z := fun i (u : Fin (m i)) => (finProdFinEquiv.symm u : Fin (n i) × Fin (n i))
  have a := Focus.first (k := fun t : Σ i, Fin (m i) => n t.1)
    (w := Sigma.snd) (hn.liftFin m) (Num.finIndex Γ m)
  have b := Focus.second (k := fun t : Σ i, Fin (m i) => n t.1)
    (w := Sigma.snd) (hn.liftFin m) (Num.finIndex Γ m)
  exact Direct.Mask.bits (p := fun i u => (z i u).1 = (z i u).2) (hn.mul hn)
    (Direct.Mask.equal (x := fun t : Σ i, Fin (m i) => (z t.1 t.2).1) (y := fun t : Σ i, Fin (m i) => (z t.1 t.2).2) a b)

include h

theorem mapped :
    PermList Γ (fun i => (task (v i)).gens) ∧
    Scan.Table Γ (fun i => action (v i) (source (v i)).rep) := by
  obtain ⟨hn,hp⟩ := source_word (v := v) h
  let u := fun i => Wreath.square (v i).cover.group.subtype
  obtain ⟨a,b⟩ := Pullback.parts u (fun i => source (v i)) (hn.add hn) hp
  let l := fun i => (source (v i)).generators
  let m := fun i => (l i).length
  have r := Atom.Probe.entries (l := l) (f := fun i => ⇑(u i)) a (hn.add hn)
  have c := product_table (v := fun z : Σ i, Fin (m i) => v z.1) (hn.liftFin m)
    (fun z => (l z.1).get z.2) r
  exact ⟨Atom.Probe.mapTables (l := l) (fun i => ⇑(action (v i)))
    (a.count.congr fun _ => List.length_map _) c,
    product_table (v := v) hn (fun i => (source (v i)).rep) b⟩

theorem send : Word Γ (fun i => (task (v i)).encode) := by
  have hn := (source_word (v := v) h).1
  obtain ⟨gens,rep⟩ := mapped (v := v) h
  have hs := hn.mul hn
  exact (hs.put.append (Word.append gens (rep.inv hs))).append (marks hn)

end WindowCall

end GI.LogSquared.ProjectionRAM
end
