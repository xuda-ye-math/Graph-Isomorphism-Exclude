module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Index

@[expose] public section

/-!
# Reading the selected chief interval

Use the ordinary row weight formulas for the total and every replayed
step. The index is the first strict success. Reading the corresponding
two nodes gives the exact lower and upper generator lists.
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


include hn in
theorem limit_num : Num Γ (fun i => limit (v i)) :=
  (hn.mul hn).congr (fun i => by rw [limit,pow_two,(v i).size])

include hn hg ha

theorem indicators :
    Num (Γ.bindFin fun i => limit (v i))
      (fun z => bit (eligible (v z.1) (s z.1) (hs z.1) (A z.1) z.2)) := by
  let m := fun i => limit (v i)
  let D := Γ.bindFin m
  have hw := Weight.total v s hs A hn hg ha
  have hB := Enumerate.replay (Γ := D) (fun z => v z.1) (fun z => s z.1)
    (fun z => hs z.1) (fun z => A z.1) (hn.liftFin m) (hg.liftFin m) (ha.liftFin m)
    (Num.finIndex Γ m)
  have hc := Weight.cost (Γ := D) (fun z => v z.1) (fun z => s z.1)
    (fun z => hs z.1) _ (hn.liftFin m) (hg.liftFin m) hB
  have h₁ := (Num.const D 2).mul (hw.liftFin m)
  have h₂ := (Num.const D 3).mul hc
  apply (h₁.iteLt h₂ (Num.const D 1) (Num.const D 0)).congr
  intro z
  split
  · exact (bit_true ‹_›).symm
  exact (bit_false ‹_›).symm

theorem empty : Num Γ (fun i => bit (Compute.choose (v i).D (s i) (hs i) (A i) = none)) := by
  apply (noneFin (limit_num v hn) (p := fun i => eligible (v i) (s i) (hs i) (A i))
    (indicators v s hs hn hg A ha)).congr
  intro i
  rw [no_choice]

theorem endpoints (r : ∀ i, Compute.Row (A i))
    (hr : ∀ i, Compute.choose (v i).D (s i) (hs i) (A i) = some (r i)) :
    Shown Γ v (fun i => (r i).lower.gens) ∧ Shown Γ v (fun i => (r i).upper.gens) := by
  classical
  let P := fun i => eligible (v i) (s i) (hs i) (A i)
  have first (i : α) : ∃ j, P i j ∧ ∀ k, k.val < j.val → ¬ P i k := by
    let S := Finset.univ.filter (P i)
    obtain ⟨j,hj⟩ := chosen _ _ _ _ (hr i)
    obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image S Fin.val
      (show S.Nonempty from ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩)
    exact ⟨t,(Finset.mem_filter.mp ht).2,fun k hk hp =>
      (Nat.not_le.mpr hk) (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))⟩
  choose j hj hmin using first
  have hindex := firstFin (limit_num v hn) (p := P) (indicators v s hs hn hg A ha) j hj hmin
  let B := fun i => rowAt (v i) (s i) (hs i) (A i) (j i).val
  have hlow := Enumerate.replay v s hs A hn hg ha hindex
  have hupp := Enumerate.advance v s hs B hn hg hlow
  have eq (i : α) : B i = (r i).lower ∧
      Enumerate.next (v i) (s i) (hs i) (B i) = (r i).upper := by
    obtain ⟨x,hx,hl,hu⟩ := passed _ _ _ _ (j i) (hj i)
    rw [hr] at hx
    cases Option.some.inj hx
    exact ⟨hl,hu⟩
  constructor
  · apply Word.congr hlow
    intro i
    exact congrArg (fun b : NodeAt (v i) => (Codec.permutation _).list.put
      (b.gens.map (v i).act)) (eq i).1
  apply Word.congr hupp
  intro i
  exact congrArg (fun b : NodeAt (v i) => (Codec.permutation _).list.put
    (b.gens.map (v i).act)) (eq i).2

end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

