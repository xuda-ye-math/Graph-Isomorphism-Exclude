module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Input
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Columns
public import GIMachine.Quartic.Affine.TopOnly.Columns
public import GIMachine.Quartic.Affine.Advance.Sum
public import GIMachine.Quartic.Aligned.Common.Transport

@[expose] public section

/-!
# Reading a pair of panels on a common window

The two faithful presentations can have different degrees. Their
ordered equal-top list pairs each first generator with the chosen
lift on the second side and appends the kernel of that side. Only
then is the list compressed in the product action.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open Aligned.Common (reduced_list subgroup_list)

variable {α β : Type} {Γ : Context α} {d m l s k n : α → ℕ}
    {G H Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] [∀ i, Group (Q i)]
    {D : ∀ i, Linked.Window (Q i) (k i) (n i)}

def liftedImage {d l s : ℕ} {H Q : Type} [Group H] [Group Q]
    (N : Numbered d l H) (U : Numbered d s Q) (f : H →* Q) (b : Q) :=
  N.action ((N.lifting U f).pick b)

theorem Column.liftOne
    (N : ∀ i, Numbered (d i) (l i) (H i))
    (U : ∀ i, Numbered (d i) (s i) (Q i))
    (f : ∀ i, H i →* Q i)
    (w : Column Γ N (fun i => (U i).action.comp (f i)))
    (b : ∀ i, Q i) (hb : Scan.Table Γ (fun i => (U i).action (b i))) :
    Scan.Table Γ (fun i => liftedImage (N i) (U i) (f i) (b i)) :=
  Affine.TopOnly.Columns.pick (fun i => (N i).action) (fun i => (U i).action)
    f (fun i => (N i).gens) w.degree w.size w.source w.image b hb

theorem Column.liftList
    (N : ∀ i, Numbered (d i) (l i) (H i))
    (U : ∀ i, Numbered (d i) (s i) (Q i))
    (f : ∀ i, H i →* Q i)
    (w : Column Γ N (fun i => (U i).action.comp (f i)))
    (b : ∀ i, G i →* Q i) (L : ∀ i, List (G i))
    (hb : PermList Γ (fun i => (L i).map ((U i).action.comp (b i)))) :
    PermList Γ (fun i => (L i).map fun g =>
      liftedImage (N i) (U i) (f i) (b i g)) := by
  let a := fun i => (L i).length
  have ht := Atom.Probe.entries (l := L) (f := fun i => (U i).action.comp (b i)) hb w.size
  have hc := Atom.Probe.count (l := L) (f := fun i => (U i).action.comp (b i)) hb
  have hl := Column.liftOne (Γ := Γ.bindFin a) (fun y => N y.1)
    (fun y => U y.1) (fun y => f y.1)
    (w.liftFin a) (fun y => b y.1 ((L y.1).get y.2)) ht
  exact Atom.Probe.mapTables (l := L) (fun i g =>
    liftedImage (N i) (U i) (f i) (b i g)) hc hl

structure Panels (Γ : Context α)
    (P : ∀ i, Panel (D i) (G i)) (R : ∀ i, Panel (D i) (H i))
    (M : ∀ i, Numbered (d i) (m i) (G i)) (N : ∀ i, Numbered (d i) (l i) (H i))
    (U : ∀ i, Numbered (d i) (s i) (Q i)) : Prop where
  parameter : Num Γ d
  left : Column Γ M (fun i => (U i).action.comp (P i).top)
  right : Column Γ N (fun i => (U i).action.comp (R i).top)
  first : Column Γ M (fun i => (P i).action)
  second : Column Γ N (fun i => (R i).action)
  rows : Column Γ U (fun i => (D i).rows)
  incidence : Word Γ (fun i => (List.ofFn fun j => List.ofFn
    (fun p => decide ((D i).owner p = j) && (D i).active p)).flatten)

namespace Panels

variable {P : ∀ i, Panel (D i) (G i)} {R : ∀ i, Panel (D i) (H i)}
    {M : ∀ i, Numbered (d i) (m i) (G i)} {N : ∀ i, Numbered (d i) (l i) (H i)}
    {U : ∀ i, Numbered (d i) (s i) (Q i)} (h : Panels Γ P R M N U)
include h

theorem picks :
    PermList Γ (fun i => (M i).gens.map fun g =>
      (N i).action (((N i).lifting (U i) (R i).top).pick ((P i).top g))) :=
  Column.liftList N U (fun i => (R i).top) h.right
    (fun i => (P i).top) (fun i => (M i).gens) h.left.image

theorem kernel :
    PermList Γ (fun i => ((N i).lifting (U i) (R i).top).kernel.map (N i).action) :=
  Affine.TopOnly.Columns.kernel (fun i => (N i).action) (fun i => (U i).action)
    (fun i => (R i).top) (fun i => (N i).gens) h.right.degree h.rows.degree
    h.right.source h.right.image

theorem listPairs : PermList Γ (fun i =>
    ((P i).listPairs (R i) (M i) (N i) (U i)).map ((M i).product (N i)).action) := by
  let v := fun i => ((N i).lifting (U i) (R i).top).kernel
  have ha := Affine.Principal.SumRows.join (fun i => (M i).gens) (fun i => (M i).action)
    (fun i g => (N i).action (((N i).lifting (U i) (R i).top).pick ((P i).top g)))
    h.left.degree h.right.degree h.left.source h.picks
  have hl := Affine.Principal.SumRows.ones v h.left.degree
    (h.kernel.count.congr fun _ => List.length_map _)
  have hb := Affine.Principal.SumRows.join v (fun i _ => (1 : Perm (m i)))
    (fun i => (N i).action) h.left.degree h.right.degree hl h.kernel
  apply Word.congr (ha.append hb)
  intro i
  apply congrArg (Codec.permutation _).list.put
  simp only [Panel.listPairs,Panel.matched,productGenerators,List.map_nil,List.nil_append,
    List.map_append,List.map_map,Function.comp_def,MonoidHom.inr_apply]
  refine congrArg₂ (· ++ ·) rfl ?_
  apply List.map_congr_left
  intro y _
  exact congrArg (fun z => Affine.Principal.SumRows.disjoint z ((N i).action y))
    (map_one (M i).action).symm

theorem cover :
    PermList Γ (fun i => ((P i).numbering (R i) (M i) (N i) (U i)).gens.map
      ((P i).numbering (R i) (M i) (N i) (U i)).action) := by
  apply Word.congr (h.listPairs.compressed (h.left.degree.add h.right.degree))
  intro i
  apply congrArg (Codec.permutation _).list.put
  let V := ((M i).product (N i)).subgroup _ _
    ((P i).listPairs_eq (R i) (M i) (N i) (U i))
  exact (congrArg compressGenerators (subgroup_list _ _ _ _).symm).trans
    (reduced_list V V.action V.injective).symm

theorem numbered : PermList Γ (fun i => (U i).reduced.gens.map (U i).action) := by
  apply Word.congr (h.rows.source.compressed h.rows.degree)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (reduced_list (U i) (U i).action (U i).injective).symm

end Panels
end GI.RAM.Quartic.Focus


