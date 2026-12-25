module

public import Isomorphism.LogSquared.CoreRAM.Alphabet
public import Isomorphism.SingleExponential.Ordinary.Alphabet.Visible
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Inner
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Factor
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Membership
public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Rank

@[expose] public section

/-!
# Access to every alphabet of a marked board

The board supplies a degree bound for the simple factors. This bounds
the letters of each alphabet, including its regular case.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Abelian.Heavy.Compute.Central GI.Faithful

variable {α β : Type} {Γ : Formula.Context α} {v : α → Atom.View}
    {F : ∀ i, BoardAt (v i)} (h : Prepared Γ v F)
    (hn : Num Γ (fun i => (v i).n))


open RowMarks

def Bounded (u : Atom.View) (D : BoardAt u) (m : ℕ) :=
  ∀ k : D.Index, GI.EmbedsSym m (D.Atom k)

structure Ready (Γ : Formula.Context α) (v : α → Atom.View)
    (F : ∀ i, BoardAt (v i)) (m : α → ℕ) : Prop extends Prepared Γ v F where
  degree : Num Γ (fun i => (v i).n)
  cap : Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (m i))
  bound : ∀ i, Bounded (v i) (F i) (m i)

abbrev catalogue (u : Atom.View) (D : BoardAt u) {m : ℕ} (hb : Bounded u D m)
    (k : D.Index) : Catalogue where
  v := Affine.Height.target (D.factors.item k)
  finite := inferInstanceAs (Finite (D.Atom k))
  simple := inferInstanceAs (IsSimpleGroup (D.Atom k))
  perfect := inferInstanceAs (Group.IsPerfect (D.Atom k))
  s := D.atomGens k
  hs := D.atom_generated k
  cap := GI.Enumeration.workScale m
  bound := (hb k).card.trans (GI.Enumeration.factorial_le_work m)

namespace Ready

variable {m : α → ℕ} (r : Ready Γ v F m)

include r

theorem reindex (e : β → α) :
    Ready (Γ.reindex e) (fun z => v (e z)) (fun z => F (e z)) (fun z => m (e z)) :=
  ⟨r.toPrepared.reindex e,r.degree.reindex e,r.cap.reindex e,fun z => r.bound (e z)⟩

theorem liftFin (k : α → ℕ) :
    Ready (Γ.bindFin k) (fun z => v z.1) (fun z => F z.1) (fun z => m z.1) :=
  ⟨r.toPrepared.liftFin k,r.degree.liftFin k,r.cap.liftFin k,fun z => r.bound z.1⟩

theorem projection (a : ∀ i, (F i).Index) (ha : Num Γ (fun i => (a i).val)) :
    Known Γ (fun i => (v i).restrict (F i).W) (fun i => (F i).gens)
      (fun i => (F i).factors.item (a i)) :=
  select_factor r.projections a ha

theorem data (a : ∀ i, (F i).Index) (ha : Num Γ (fun i => (a i).val)) :
    Catalogue.Display Γ (fun i => catalogue (v i) (F i) (r.bound i) (a i)) := by
  have e := r.projection a ha
  refine GI.LogSquared.CoreRAM.Clock.alphabet m r.cap e.degree (Word.congr e.images ?_)
    (fun i => r.bound i (a i)) (fun _ => rfl)
  intro i
  dsimp only [catalogue,Board.atomGens]
  erw [List.map_map]
  rfl

theorem length : Num Γ (fun i => (F i).points.length) := by
  let k := fun i => (F i).factors.maps.length
  have ht := ((r.liftFin k).data (fun z => z.2) (Num.finIndex Γ k)).size
  apply (Num.sumFin r.projections.count
    (f := fun i a => ((F i).alphabet a).points.length) ht).congr
  intro i
  rw [← Board.mark_card,Board.Mark,Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  exact (Nat.card_fin _).symm

end Ready
end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

