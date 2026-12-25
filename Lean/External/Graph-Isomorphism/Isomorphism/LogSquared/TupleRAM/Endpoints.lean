module

public import Isomorphism.LogSquared.TupleRAM.Screen

@[expose] public section

/-! # Membership before and after one suffix step, including the closing step -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

theorem tailRows {X : α → Type} {l : ∀ i, List (X i)} {f : ∀ i, X i → Bits}
    (h : Archive.Visible Γ f l) {j : α → ℕ} (hj : Num Γ j) :
    Archive.Visible Γ f (fun i => (l i).drop (j i)) := by
  let n := fun i => ((l i).drop (j i)).length
  let a : ∀ z : Σ i, Fin (n i), Fin (l z.1).length := fun z =>
    ⟨j z.1 + z.2.val,by
      have t := z.2.isLt
      simp only [n,List.length_drop] at t
      omega⟩
  apply Archive.visible ((h.count.sub hj).congr fun _ => List.length_drop.symm)
  apply ((h.liftFin n).get a ((hj.liftFin n).add (Num.finIndex Γ n))).congr
  intro z
  simp only [List.get_eq_getElem,List.getElem_drop,a]

def lower (p : Quest) (j : Fin (p.chosen.length+1)) : Subgroup p.d.G :=
  (Fin.cases (motive := fun _ : Fin (p.chosen.length+1) => Star.Node p.d.G) (last p.τ p.i p.σ p.chosen)
    (fun k : Fin p.chosen.length => Star.fixed p.σ (p.chosen.drop k.val)) j).group

def upper (p : Quest) (j : Fin (p.chosen.length+1)) : Subgroup p.d.G :=
  (Star.fixed p.σ (p.chosen.drop j.val)).group

theorem lower_iff (p : Quest) (j : Fin (p.chosen.length+1)) (x : p.d.G) :
    x ∈ lower p j ↔ x ∈ (Star.fixed p.σ (p.chosen.drop (j.val-1))).group ∧
      ¬ (j.val ≤ 0 ∧ ¬ x ∈ p.τ.stabilizer p.i) := by
  cases j using Fin.cases with
  | zero =>
    simp only [lower,Fin.cases_zero,Fin.val_zero,Nat.zero_sub,List.drop_zero,le_refl,
      true_and,not_not]
    rfl
  | succ k =>
    simp [lower]

end GI.LogSquared.Wide.Wire.TuplePlay
end
