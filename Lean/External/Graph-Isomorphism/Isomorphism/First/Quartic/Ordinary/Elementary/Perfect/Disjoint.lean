module

public import GITheory.Abelian.Realize.Blocks
public import GIMachine.First.Atom.Prime.Arithmetic
public import GIMachine.First.Scan.Permutations

@[expose] public section

/-!
# A formula for a disjoint wreath action

Decode the row and column by division by the number of letters. For the
inverse permutation the base coordinate acts at the source row. This
avoids a lookup at the destination and fixes the orientation of both
actions, including the case where there are no points to query.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.RAM.First

variable {α : Type} {Γ : Formula.Context α} {m n : α → ℕ}
    {G I : α → Type} [∀ i, Group (G i)] (e : ∀ i, I i ≃ Fin (m i))
    (ρ : ∀ i, G i →* Equiv.Perm (Fin (n i))) (w : ∀ i, Wreath (G i) (I i))

theorem disjointWord (hm : Num Γ m) (hn : Num Γ n)
    (route : ∀ {β : Type} (Δ : Formula.Context β) (f : β → α) (r : Γ.Key → Δ.Key),
      (∀ k t, Δ.val (r k) t = Γ.val k (f t)) → ∀ j : ∀ t, I (f t),
      Num Δ (fun t => (e (f t) (j t)).val) →
      Num Δ (fun t => (e (f t) ((w (f t)).outer⁻¹ (j t))).val) ∧
        Scan.Table Δ (fun t => ρ (f t) ((w (f t)).base (j t)))) :
    Scan.Table Γ (fun i => Wreath.disjoint (e i) (ρ i) (w i)) := by
  let k := fun i => m i * n i
  let B := fun i => Wreath.blockLetters (e i) (n i)
  let J := fun t : Σ i, Fin (k i) => ((B t.1).symm t.2).1
  let A := fun t : Σ i, Fin (k i) => ((B t.1).symm t.2).2
  have hk := Num.finIndex Γ k
  have hd := Atom.Prime.divide hk (hn.liftFin k)
  have hj : Num (Γ.bindFin k) (fun t => (e t.1 (J t)).val) := by
    apply hd.congr
    intro t
    exact congrArg Fin.val ((e t.1).apply_symm_apply t.2.divNat).symm
  have ha : Num (Γ.bindFin k) (fun t => (A t).val) :=
    (hk.sub ((hn.liftFin k).mul hd)).congr fun _ => Nat.mod_eq_sub_mul_div.symm
  obtain ⟨ho,hb⟩ := route (Γ.bindFin k) Sigma.fst some (fun _ _ => rfl) J hj
  have ht := (hb.inv (hn.liftFin k)).apply (j := A) ha
  have hinv : Scan.Table Γ (fun i => (Wreath.disjoint (e i) (ρ i) (w i))⁻¹) := by
    apply Scan.table (hm.mul hn)
    apply (ht.add ((hn.liftFin k).mul ho)).congr
    intro t
    let b := (B t.1).symm t.2
    have h := Wreath.disjoint_apply (e t.1) (ρ t.1) (w t.1) b.1 b.2
    rw [Prod.mk.eta,Equiv.apply_symm_apply] at h
    exact congrArg Fin.val h.symm
  apply Word.congr (hinv.inv (hm.mul hn))
  intro i
  simp only [inv_inv]

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
