module

public import Isomorphism.LogSquared.CoordinateRAM.PointLaw

@[expose] public section

/-! # Read a numbered entry through a permutation image, with identity padding -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

variable {n : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
  {l : ∀ i, List (G i)} {j k m : α → ℕ}

theorem padded (f : ∀ i, G i →* Perm (n i))
    (p : PermList Γ (fun i => (l i).map (f i))) (hn : Num Γ n) (hj : Num Γ j) :
    Scan.Table Γ (fun i => f i ((l i)[j i]?.getD 1)) := by
  have len := Atom.Probe.count (l := l) (f := fun i => ⇑(f i)) p
  let P := fun i => (l i).length ≤ j i
  have t : Num Γ (fun i => bit (P i)) :=
    (bit_isZero (len.sub hj)).congr fun _ => congrArg bit (propext Nat.sub_eq_zero_iff_le)
  apply cases_word t
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    apply Word.congr (Scan.Table.identity (hn.weaken inc))
    intro i
    simp only [List.getElem?_eq_none (show (l i.val).length ≤ j i.val from i.property),
      Option.getD_none,map_one]
    rfl
  · let e := @Subtype.val α (fun i => ¬P i)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    let r := fun i : {i // ¬P i} => (⟨j i.val,Nat.lt_of_not_ge i.property⟩ :
      Fin (l i.val).length)
    apply Word.congr (Atom.Probe.get (l := fun i => l (e i))
      (f := fun i => ⇑(f (e i))) (Word.weaken p inc) (hn.weaken inc)
      (i := r) (hj.weaken inc))
    intro i
    simp only [List.getElem?_eq_getElem (show j i.val < (l i.val).length from (r i).isLt),
      Option.getD_some]
    rfl

theorem mapped_default {A B : Type} [Group A] [Group B] (f : A →* B)
    (v : List A) (k : ℕ) : (v.map f)[k]?.getD 1 = f (v[k]?.getD 1) := by
  rw [List.getElem?_map]
  cases v[k]? <;> simp

theorem readLaw (f : ∀ i, G i →* Perm (n i))
    (hf : ∀ i, Function.Injective (f i))
    (p : PermList Γ (fun i => (l i).map (f i))) (hn : Num Γ n)
    (hj : Num Γ j) (hk : Num Γ k) (hm : Num Γ m) :
    Num Γ (fun i => bit (law (l i) (j i) (k i) (m i))) := by
  have t := fun {r : α → ℕ} (hr : Num Γ r) => padded (l := l) f p hn hr
  apply (QuarticProjection.equal hn ((t hj).mul (t hk) hn) (t hm)).congr
  intro i
  rw [← map_mul,(hf i).eq_iff]
  rfl

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
