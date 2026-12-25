module

public import GIMachine.Quartic.Affine.Advance.Bundle

@[expose] public section

/-!
# Reading, concatenating and shifting numbered colors
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace BundleCode

def vector {n : ℕ} (f : Fin n → ℕ) := Codec.nat.list.put ((List.finRange n).map f)

theorem entry {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    field (vector f) (i.val + 1) = f i := by
  let v := (List.finRange n).map f
  change field (Codec.nat.put v.length ++ GI.RAM.fields v) (i.val + 1) = f i
  have hl : i.val < v.length := by rw [show v = (List.finRange n).map f from rfl, List.length_map, List.length_finRange]; exact i.isLt
  rw [field_succ,field_fields _ _ hl]
  simp only [v,List.getElem_map,List.getElem_finRange]
  exact congrArg f (Fin.ext rfl)

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem tabulate (f : ∀ a, Fin (n a) → ℕ) (hn : Num Γ n)
    (h : Num (Γ.bindFin n) (fun z => f z.1 z.2)) : Word Γ (fun a => vector (f a)) := by
  apply (Word.vector hn (f := f) h).congr
  intro i
  change Codec.nat.list.put (List.ofFn (f i)) = _
  rw [List.ofFn_eq_map]
  rfl

def colors (A : Bundle) := vector (fun i => (A.color i).val)

theorem append (A B : α → Bundle)
    (hn : Num Γ (fun a => (A a).count)) (hm : Num Γ (fun a => (B a).count))
    (hk : Num Γ (fun a => (A a).colors))
    (ha : Word Γ (fun a => colors (A a))) (hb : Word Γ (fun a => colors (B a))) :
    Word Γ (fun a => colors ((A a).sum (B a))) := by
  let n := fun a => (A a).count + (B a).count
  have hi := Num.finIndex Γ n
  have hd := hn.liftFin n
  have l := (ha.liftFin n).field (hi.add (Num.const _ 1))
  have r := (hk.liftFin n).add ((hb.liftFin n).field ((hi.sub hd).add (Num.const _ 1)))
  apply tabulate (n := n) (fun a i => (((A a).sum (B a)).color i).val) (hn.add hm)
  apply (hi.iteLt hd l r).congr
  rintro ⟨a,i⟩
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := (A a).count) (n := (B a).count)).surjective i
  cases j with
  | inl j =>
    simp only [colors,finSumFinEquiv_apply_left,Fin.val_castAdd,
      ite_eq_left j.isLt,color_left,entry]
  | inr j =>
    simp only [colors,finSumFinEquiv_apply_right,Fin.val_natAdd,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right (A a).count j.val)),
      Nat.add_sub_cancel_left,color_right,entry]

end BundleCode
end GI.RAM.First.Quartic.Inflation.Affine.Principal
