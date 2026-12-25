module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Response
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Pull
public import GIReduce.Abelian.Preliminary.Pairs

@[expose] public section

/-!
# Recovering a coset through a chart with invisible generators

Use the specified target-first paired base for all lifts, including
the representative. The kernel follows the lifted generators in the
answer. In particular, the chart homomorphism need not be injective.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

open GI.RAM GI.RAM.Formula GI.Faithful GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Large.Linear GI.RAM.QuarticProjection.Wide GI.Abelian.Preliminary

variable {α : Type} {Γ : Formula.Context α} (v w : α → Atom.View)
    (s : ∀ i, List (v i).G) (e : ∀ i, (v i).G →* (w i).G)
    (r : ∀ i, List (w i).G)
    (hn : Num Γ (fun i => (v i).n)) (hm : Num Γ (fun i => (w i).n))
    (hs : PermList Γ (fun i => (s i).map (v i).act))
    (he : PermList Γ (fun i => (s i).map fun x => (w i).act (e i x)))
    (hr : PermList Γ (fun i => (r i).map (w i).act))

include hn hm hs he hr

theorem pairs : PermList Γ (fun i => (graph (e i) (s i) (r i)).map
    (Atom.General.Paired.view (v i) (w i)).act) := by
  have h := Quartic.Inflation.Solvable.Additive.graph v w s (fun i => ⇑(e i)) hn hm hs he
  have h' := Joint.additional v w hn hm r hr
  apply Word.congr (PermList.append h h')
  intro i
  dsimp only
  rw [graph,List.map_append]

theorem lifted (t : ∀ i, List (w i).G)
    (ht : PermList Γ (fun i => (t i).map (w i).act)) :
    PermList Γ (fun i => (GI.Paired.pullList (v i).D.ρ (w i).D.ρ
      (v i).D.points (w i).D.points (graph (e i) (s i) (r i)) (t i)).map (v i).act) := by
  let ps := fun i => graph (e i) (s i) (r i)
  have hp := pairs v w s e r hn hm hs he hr
  have hk := Joint.kernel v w ps hn hm hp
  let k := fun i => (t i).length
  let lift := fun i => GI.Paired.lift (v i).D.ρ (w i).D.ρ (v i).D.points (w i).D.points (ps i)
  have hy := Atom.Probe.entries (l := t) (f := fun i => ⇑(w i).act) ht hm
  have hl := Joint.recover (fun z : Σ i, Fin (k i) => v z.1)
    (fun z => w z.1) (fun z => ps z.1) (hn.liftFin k) (hm.liftFin k)
    (hp.liftFin k) (fun z => (t z.1).get z.2) hy
  have hf := Atom.Probe.mapTables (l := t) (n := fun i => (v i).n)
    (fun i y => (v i).act (lift i y)) (Atom.Probe.count (l := t)
      (f := fun i => ⇑(w i).act) ht) hl
  apply Word.congr (PermList.append hf hk)
  intro i
  dsimp only
  rw [GI.Paired.pullList,List.map_append,List.map_map]
  rfl

theorem pulled (c : ∀ i, GI.Tables.Answer (w i).G)
    (hc : Word Γ (fun i => Jobs.response (w i).act (c i))) :
    Word Γ (fun i => Jobs.response (v i).act
      ((c i).map (pullCoset (e i) (s i) (r i) (v i).D (w i).D))) := by
  let b := fun i => (c i).getD ⟨[],1⟩
  obtain ⟨hl,hy⟩ := parts (fun i => (w i).act) c hm hc
  have hp := pairs v w s e r hn hm hs he hr
  have hd := lifted v w s e r hn hm hs he hr (fun i => (b i).generators) hl
  have ht := Joint.recover v w (fun i => graph (e i) (s i) (r i))
    hn hm hp (fun i => (b i).rep) hy
  apply (hc.iteTop ((Word.bit Γ true).append (Word.append hd ht)) (Word.bit Γ false)).congr
  intro i
  dsimp only [b]
  cases c i <;> rfl

omit hs he hr in
theorem pulledVia (f : ∀ i, (v i).G →* Perm (v i).n) (g : ∀ i, (w i).G →* Perm (w i).n)
    (hf : ∀ i, (v i).act = f i) (hg : ∀ i, (w i).act = g i)
    (hl : PermList Γ (fun i => (s i).map (f i)))
    (hd : PermList Γ (fun i => ((s i).map (e i)).map (g i)))
    (hi : PermList Γ (fun i => (r i).map (g i)))
    (c : ∀ i, GI.Tables.Answer (w i).G)
    (hc : Word Γ (fun i => Jobs.response (g i) (c i))) :
    Word Γ (fun i => Jobs.response (f i)
      ((c i).map (pullCoset (e i) (s i) (r i) (v i).D (w i).D))) := by
  have h := pulled v w s e r hn hm
    (hl.congr (fun i => by dsimp only; rw [hf]))
    (hd.congr (fun i => by dsimp only; rw [hg,List.map_map]; rfl))
    (hi.congr (fun i => by dsimp only; rw [hg]))
    c (hc.congr (fun i => by rw [hg]))
  exact h.congr (fun i => by rw [hf])

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

