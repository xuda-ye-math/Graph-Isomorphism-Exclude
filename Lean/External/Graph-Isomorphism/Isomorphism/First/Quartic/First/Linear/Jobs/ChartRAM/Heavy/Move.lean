module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Moving

@[expose] public section

/-!
# Computing the factor index under conjugation

Both boards supply generator images on all of their simple projections.
The covering table supplies conjugates of arbitrary source elements.
Together these suffice to locate each destination factor.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Abelian.Heavy.Compute.Central GI.Faithful


structure PassData {α : Type} (Γ : Formula.Context α) (v : α → Atom.View)
    (F D : ∀ i, BoardAt (v i)) (u : ∀ i, Board.Pass (F i) (D i))
    (g : ∀ i, Perm (v i).n) (m : α → ℕ) : Prop where
  src : Ready Γ v F m
  dst : Ready Γ v D m
  table : Scan.Table Γ g
  acts : ∀ i, ByConj (v i) (u i) (g i)

namespace PassData

variable {α β : Type} {Γ : Formula.Context α} {v : α → Atom.View}
    {F D : ∀ i, BoardAt (v i)} {m : α → ℕ}
    {u : ∀ i, Board.Pass (F i) (D i)} {g : ∀ i, Perm (v i).n}
    (h : PassData Γ v F D u g m)


include h

theorem liftFin (k : α → ℕ) :
    PassData (Γ.bindFin k) (fun z => v z.1) (fun z => F z.1) (fun z => D z.1)
      (fun z => u z.1) (fun z => g z.1) (fun z => m z.1) :=
  ⟨h.src.liftFin k,h.dst.liftFin k,h.table.liftFin k,fun z => h.acts z.1⟩

theorem reindex (e : β → α) :
    PassData (Γ.reindex e) (fun z => v (e z)) (fun z => F (e z)) (fun z => D (e z))
      (fun z => u (e z)) (fun z => g (e z)) (fun z => m (e z)) :=
  ⟨h.src.reindex e,h.dst.reindex e,h.table.reindex e,fun z => h.acts (e z)⟩

theorem mapped (l : ∀ i, List (F i).W)
    (hl : Shown Γ (fun i => (v i).restrict (F i).W) l) :
    Shown Γ (fun i => (v i).restrict (D i).W) (fun i => transported (v i) (u i) (l i)) :=
  Word.congr (PermList.conjugates hl h.table h.src.degree) (fun i =>
    congrArg (Codec.permutation _).list.put (transported_map (v i) (u i) (l i) (g i) (h.acts i)).symm)

theorem test (a : ∀ i, (F i).Index) (b : ∀ i, (D i).Index)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Num Γ (fun i => bit (b i = (u i).move (a i))) := by
  have sa := (h.src.projection a ha).restrict (fun i => (F i).generated)
    h.src.degree h.src.generators _ h.src.generators
  have ta := h.mapped (fun i => roots (v i) (F i) (a i)) sa
  have tb := (h.dst.projection b hb).restrict (fun i => (D i).generated)
    h.dst.degree h.dst.generators _ h.dst.generators
  apply (bit_and (ta.included tb h.dst.degree) (tb.included ta h.dst.degree)).congr
  intro i
  exact congrArg bit (propext ((test_move (v i) (u i) (a i) (b i)).trans eq_comm))

theorem move (a : ∀ i, (F i).Index) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => ((u i).move (a i)).val) := by
  let n := fun i => (D i).factors.maps.length
  exact RowMarks.locate h.dst.projections.count (fun i => (u i).move (a i))
    ((h.liftFin n).test (fun z => a z.1) Sigma.snd (ha.liftFin n) (Num.finIndex Γ n))

end PassData
end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

