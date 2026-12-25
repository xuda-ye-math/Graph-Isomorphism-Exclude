module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Return
public import GIReduce.Abelian.Types.Ordinary.Quartic.OrbitLayout
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Owner indices in the numbered orbit chart

Every marker owns its own row. For a point in the repeated block,
the quotient of its local address by the block width determines the
row. The formula remains total when there are no local points.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Labels

theorem owner_value {q n : ℕ} (y : Fin (q + q*n)) :
    (Wreath.rowOwner q n y).val = if y.val < q then y.val else (y.val - q) / n := by
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := q) (n := q*n)).surjective y
  cases z with
  | inl j =>
    change (Wreath.rowOwner q n (Wreath.blockNumbering q n (.inl j))).val =
      if j.val < q then j.val else (j.val - q) / n
    rw [Wreath.rowOwner_marker,ite_eq_left j.isLt]
  | inr x =>
    have he : finSumFinEquiv (Sum.inr x : Fin q ⊕ Fin (q*n)) =
        Wreath.blockNumbering q n (.inr (finProdFinEquiv.symm x)) := by
      change _ = finSumFinEquiv (.inr (finProdFinEquiv (finProdFinEquiv.symm x)))
      rw [Equiv.apply_symm_apply]
    rw [finSumFinEquiv_apply_right,Fin.val_natAdd,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
    rw [finSumFinEquiv_apply_right] at he
    rw [he,Wreath.rowOwner_local]
    rfl

theorem owner_indices {α : Type} {Γ : Formula.Context α} {q n : α → ℕ}
    (hq : Num Γ q) (hn : Num Γ n) :
    Word Γ (fun i => Principal.Numbering.indices (Wreath.rowOwner (q i) (n i))) := by
  let l := fun i => q i + q i * n i
  have hi := Num.finIndex Γ l
  have hd := hq.liftFin l
  have hz := Atom.Prime.divide (hi.sub hd) (hn.liftFin l)
  apply Word.vector (hq.add (hq.mul hn)) (f := fun i y => (Wreath.rowOwner (q i) (n i) y).val)
  exact (hi.iteLt hd hi hz).congr fun z => (owner_value z.2).symm

theorem slot_map {q : ℕ} (p : Perm q) (f : Fin q → ℕ)
    (h : ∀ j, (p j).val + 1 = f j) :
    (Codec.permutation q).put p = Codec.nat.list.put ((List.finRange q).map f) := by
  have he : (List.finRange q).map f = (List.ofFn (⇑p)).map (fun j => j.val+1) := by
    rw [List.finRange, List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (h i).symm)
  rw [he]
  change Codec.nat.put (List.ofFn (⇑p)).length ++
      (List.ofFn (⇑p)).flatMap (Codec.label _).put =
    Codec.nat.put ((List.ofFn (⇑p)).map (fun j => j.val+1)).length ++
      ((List.ofFn (⇑p)).map (fun j => j.val+1)).flatMap Codec.nat.put
  rw [List.length_map,List.flatMap_map]
  rfl

end Labels

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
