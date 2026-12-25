module

public import Isomorphism.LogSquared.ModelRAM.Trials
public import GIMachine.Quartic.Affine.Spectral.Index
public import GIMachine.Quartic.Affine.Labels.Radix

@[expose] public section

/-! # Coordinates of the actual lexicographic tuple list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)

variable {X : Type}

private theorem row (u : List X) (a : ℕ) (k : Fin (tuples u (a+1)).length) :
    ∃ (x : Fin u.length) (y : Fin (tuples u a).length),
      x.val = k.val / u.length^a ∧ y.val = k.val % u.length^a ∧
      (tuples u (a+1)).get k = Fin.cons (u.get x) ((tuples u a).get y) := by
  let f : X × (Fin a → X) → (Fin (a+1) → X) := fun z => Fin.cons z.1 z.2
  have e : tuples u (a+1) = (u ×ˢ tuples u a).map f := by
    change _ = (u.flatMap fun x => (tuples u a).map fun y => (x,y)).map f
    rw [tuples,List.map_flatMap]
    simp only [List.map_map,Function.comp_def,f]
  let i := k.cast (e ▸ List.length_map _ : (tuples u (a+1)).length = (u ×ˢ tuples u a).length)
  let j := i.cast (List.length_product ..)
  refine ⟨j.divNat,j.modNat,?_,?_,?_⟩
  · change k.val / (tuples u a).length = _
    simp only [tuples_size]
  · change k.val % (tuples u a).length = _
    simp only [tuples_size]
  · have g := congrArg f (Spectral.pair_get u (tuples u a) i)
    rw [List.get_of_eq e,List.get_eq_getElem,List.getElem_map]
    exact g

def digit (b a k j : ℕ) := k % b^(a-j) / b^(a-(j+1))

theorem coordinate (u : List X) (a : ℕ) (k : Fin (tuples u a).length) (j : Fin a) :
    ∃ x : Fin u.length, x.val = digit u.length a k.val j.val ∧
      u.get x = (tuples u a).get k j := by
  induction a with
  | zero => exact Fin.elim0 j
  | succ a ih =>
    obtain ⟨x,y,hx,hy,e⟩ := row u a k
    rw [e]
    cases j using Fin.cases with
    | zero =>
      refine ⟨x,?_,by simp⟩
      have hk := k.isLt
      simp only [tuples_size] at hk
      simp only [digit,Fin.val_zero,Nat.sub_zero,Nat.mod_eq_of_lt hk,Nat.add_sub_cancel,hx]
    | succ j =>
      obtain ⟨z,hz,h⟩ := ih y j
      refine ⟨z,?_,by simpa only [Fin.cons_succ] using h⟩
      rw [hz,hy]
      simp only [digit,Fin.val_succ,Nat.succ_sub_succ_eq_sub,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow u.length (Nat.sub_le a j.val))]

end GI.LogSquared.Wide.Wire.ModelPlay
end
