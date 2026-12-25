module

public import Isomorphism.First.Quartic.Ordinary.RowWeight.Arithmetic
public import Isomorphism.Quartic.Affine.Height.Rates.Result
public import GIReduce.Abelian.Heavy.Charge

@[expose] public section

/-!
# Integer mass on a visible simple projection

The order and the recognition outcome come from the target generators.
The default recognition value is zero, whereas success gives a degree at
least nine. This permits an exact branch without a group-type oracle.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Weight

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.Quartic GI.Height.Compute GI.Service GI.Vector.Affine.Search
open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.Abelian.Heavy

variable {α : Type} {Γ : Formula.Context α}

theorem simple (v : α → Atom.View)
    [∀ i, IsSimpleGroup (v i).G] [∀ i, Group.IsPerfect (v i).G]
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ (fun i => (v i).n)) (hg : Shown Γ v s) :
    Num Γ (fun i => Compute.simple (v i).D (s i) (hs i)) := by
  have d := recognized binary_order (trials binary_order) profiles v s hs hn hg
  have u := Binary.log (binary_order v s hn hg)
  apply (d.iteEq (Num.const _ 0) u (Price.mass d)).congr
  intro i
  unfold Compute.simple
  cases he : Detect.recognize (v i).D (s i) (hs i) with
  | none => rfl
  | some k =>
    have h := ((Detect.recognize_iff _ _ _).mp he).1
    simp only [Option.getD_some,ite_eq_right (show k ≠ 0 by omega)]

theorem factor (v : α → Atom.View) (s : ∀ i, List (v i).G)
    (hs : ∀ i, listGroup (s i) = ⊤)
    (y : ∀ i, MapAt (v i)) (hy : Known Γ v s y)
    {n : α → ℕ} (hn : Word Γ (fun i => Binary.code (n i))) (hnz : ∀ i, n i ≠ 0) :
    Num Γ (fun i => Compute.factorMass (y i) (s i) (hs i) (n i)) := by
  let w := fun i => target (y i)
  let t := fun i => (s i).map (y i).p
  have ht (i : α) : listGroup (t i) = ⊤ := by
    rw [show t i = (s i).map (y i).p from rfl,listGroup_map,hs,
      Subgroup.map_top_of_surjective _ (y i).onto]
  have visible : Shown Γ w t := by
    apply Word.congr hy.images
    intro i
    exact congrArg (Codec.permutation (w i).n).list.put
      (List.map_map (l := s i) (f := (y i).p) (g := (target (y i)).act)).symm
  let _ : ∀ i, IsSimpleGroup (w i).G := fun i => (y i).simple
  let _ : ∀ i, Group.IsPerfect (w i).G := fun i => (y i).perfect
  have hb (i : α) : 1 < (w i).D.order (t i) := by
    change 1 < (y i).domain.order (t i)
    rw [Domain.order_eq,ht,Subgroup.card_top]
    exact Finite.one_lt_card (α := (y i).T)
  have m := logarithm (binary_order w t hy.degree visible) hn hb hnz
  exact m.mul (simple w t ht hy.degree visible)

end GI.Quartic.OrdinaryRAM.Regular.Rows.Weight

