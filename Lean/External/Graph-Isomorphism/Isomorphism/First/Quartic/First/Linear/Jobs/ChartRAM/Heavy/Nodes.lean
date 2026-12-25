module

public import Isomorphism.First.Quartic.Ordinary.RowWeight.Total
public import GIReduce.Abelian.Heavy.Central.Prepare
public import GIMachine.Quartic.Affine.Height.Fold

@[expose] public section

/-!
# Visible normal subgroups in the heavy test

All list operations preserve the order of the domain algorithms.
The test combines spans, commutators and a relative derived subgroup.
It does not require a presentation of the quotient.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Vector.Affine.Search GI.Abelian.Heavy

variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ (fun i => (v i).n)) (hg : Shown Γ v s)
    (A B U W : ∀ i, NodeAt (v i)) (ha : Shown Γ v (fun i => (A i).gens))
    (hb : Shown Γ v (fun i => (B i).gens)) (hu : Shown Γ v (fun i => (U i).gens))
    (hw : Shown Γ v (fun i => (W i).gens))


include hn hg in
theorem normal (l : ∀ i, List (v i).G) (hl : Shown Γ v l) :
    Shown Γ v (fun i => (v i).D.normal (s i) (l i)) := by
  apply Word.congr (hg.normal hl hn)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (normal_map _ (v i).D.faithful _ (v i).D.covers (v i).act (v i).faithful (v i).size _ _).symm

include hn hg in
theorem base (l : ∀ i, List (v i).G) (hl : Shown Γ v l) :
    Shown Γ v (fun i => (Compute.base (v i).D (s i) (hs i) (l i)).gens) :=
  normal v s hn hg l hl

include hn hb hw in
theorem join :
    Shown Γ v (fun i => ((B i).join (v i).D (W i)).gens) := by
  apply Word.congr ((hb.append hw).compressed hn)
  intro i
  simp only [Node.join,Atom.View.reduce,List.map_append]

include hn hg hb hw in
theorem bracket :
    Shown Γ v (fun i => (Compute.bracket (v i).D (B i) (W i) (s i) (hs i)).gens) := by
  apply normal v s hn hg (fun i => NormalList.commutators (B i).gens (W i).gens)
  apply Word.congr (hb.commutators hw hn)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.commutators_map (v i).act _ _).symm

include hn hg ha hb hu hw in
theorem test : Num Γ (fun i => bit
    (Compute.test (v i).D (A i) (B i) (U i) (W i) (s i) (hs i) = true)) := by
  let J := fun i => (W i).join (v i).D (B i)
  let C := fun i => Compute.bracket (v i).D (B i) (W i) (s i) (hs i)
  let D := fun i => (W i).derived (v i).D (s i) (hs i)
  let Y := fun i => (D i).join (v i).D (A i)
  have hj := join v hn W B hw hb
  have hc := bracket v s hs hn hg B W hb hw
  have hd : Shown Γ v (fun i => (D i).gens) := bracket v s hs hn hg W W hw hw
  have hy := join v hn D A hd ha
  have h₁ := Enumerate.halt v _ J hn hu hj
  have h₂ := Enumerate.halt v _ U hn hj hu
  have h₃ := Enumerate.halt v (fun i => (C i).gens) A hn hc ha
  have h₄ := Enumerate.halt v _ Y hn hw hy
  apply (bit_and (bit_and (bit_and h₁ h₂) h₃) h₄).congr
  intro i
  simp only [Compute.test,Bool.and_eq_true,J,C,Y,D]

end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

