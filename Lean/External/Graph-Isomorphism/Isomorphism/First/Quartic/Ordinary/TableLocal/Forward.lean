module

public import Isomorphism.First.Quartic.Ordinary.TableLocal.Generators
public import Isomorphism.First.Alternative.Short.Read.Write

@[expose] public section

/-!
# Projecting a short wreath row through a local split

The same outer permutation occurs on both sides. For every base
coordinate we evaluate the two split maps on the original element.
The new local coordinate appends the old auxiliary action on its
own disjoint summand.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.TableLocal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

section One

variable {d s : ℕ} {G : Type} [Group G] (R : Numbered d s G)
    (S : Split R) (w : Tables.Question d G)
    (z : w.problem.Source)

def sourceTop : Row s w.problem.q :=
  (fun j => R.action (z.base j).1,z.outer)

def sourceTail : Row w.extra.degree w.problem.q :=
  (fun j => (z.base j).2.val,z.outer)

def targetTop : Row S.b w.problem.q :=
  (fun j => S.top (z.base j).1,z.outer)

def targetTail : Row (S.t + w.extra.degree) w.problem.q :=
  (fun j => Lift.block S.t w.extra.degree (S.localAction (z.base j).1,(z.base j).2.val),z.outer)

end One

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {R : ∀ i, Numbered (d i) (s i) (G i)} {S : ∀ i, Split (R i)}
    {w : ∀ i, Tables.Question (d i) (G i)}

namespace Visible

variable (h : Visible Γ R S w)

include h

theorem sendRow (z : ∀ i, (w i).problem.Source)
    (ht : ShortRead.Row Γ (fun i => sourceTop (R i) (w i) (z i)))
    (hl : ShortRead.Row Γ (fun i => sourceTail (w i) (z i))) :
    ShortRead.Row Γ (fun i => targetTop (R i) (S i) (w i) (z i)) ∧
      ShortRead.Row Γ (fun i => targetTail (R i) (S i) (w i) (z i)) := by
  let q := fun i => (w i).problem.q
  let g := fun t : Σ i, Fin (q i) => ((z t.1).base t.2).1
  have a := h.liftFin q
  have b := a.transfer (fun t => (S t.1).top) a.topSize a.top g ht.base
  have c := a.transfer (fun t => (S t.1).localAction) a.localSize a.small g ht.base
  exact ⟨⟨ht.outer,b⟩,⟨hl.outer,ShortRead.block_table a.localSize a.auxiliary c hl.base⟩⟩

end Visible

section Lists

open GI.Faithful.Packet (rowCodec rowsCodec)

variable {A : α → Type} {q m : α → ℕ} (l : ∀ i, List (A i)) (g : ∀ i, A i)
    (f : ∀ i, A i → Row (m i) (q i))

theorem transmit (hq : Num Γ q) (hn : Num Γ (fun i => (l i).length))
    (hl : ShortRead.Row (Γ.bindFin (fun i => (l i).length))
      (fun t => f t.1 ((l t.1).get t.2)))
    (hr : ShortRead.Row Γ (fun i => f i (g i))) :
    Word Γ (fun i => (rowsCodec (m i) (q i)).put ((l i).map (f i),f i (g i))) := by
  have data := Restrict.flatMap_word (l := l)
    (f := fun i x => (rowCodec (m i) (q i)).put (f i x)) hn
    (hl.write (hq.liftFin (fun i => (l i).length)))
  apply ((hn.put.append data).append (hr.write hq)).congr
  intro i
  simp only [rowsCodec,Codec.pair,Codec.list,List.length_map,List.flatMap_map]

end Lists

end GI.Quartic.OrdinaryRAM.TableLocal
