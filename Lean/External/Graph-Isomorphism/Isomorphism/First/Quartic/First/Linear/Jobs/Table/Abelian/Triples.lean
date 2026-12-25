module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Lift

@[expose] public section

/-!
# Addressing the ordered parent pairs and trial labels

All pairs reserve the same number of reply frames. An unsuccessful
alignment will produce an empty answer in each slot. This convention
makes the address independent of earlier outcomes and their lengths.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Quartic.LowerOps (flat)

namespace Triples

abbrev Id (m q : ℕ) := (Fin m × Fin m) × Fin q

def jobs (m q : ℕ) : List (Id m q) := (Tables.Layer.pairs m).product (List.finRange q)

variable {m q : ℕ}

theorem length : (jobs m q).length = m * m * q := by
  unfold jobs Tables.Layer.pairs
  erw [List.length_product,List.length_product,List.length_finRange,List.length_finRange]

theorem bound {i j n k : ℕ} (hi : i < n) (hj : j < k) : i*k+j < n*k :=
  (Nat.add_lt_add_left hj (i*k)).trans_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right k hi)

def index (a b : Fin m) (j : Fin q) : Fin (jobs m q).length :=
  ⟨(a.val*m+b.val)*q+j.val,by rw [length]; exact bound (bound a.isLt b.isLt) j.isLt⟩

theorem product {A B : Type} (l : List A) (t : List B) (i j : ℕ) (a : A) (b : B)
    (ha : l[i]? = some a) (hb : t[j]? = some b) :
    (l.product t)[i*t.length+j]? = some (a,b) := by
  induction l generalizing i with
  | nil => simp at ha
  | cons x l ih =>
    change (t.map (fun y => (x,y)) ++ l.product t)[i*t.length+j]? = _
    cases i with
    | zero =>
      have h : j < t.length := by
        by_contra! e
        rw [List.getElem?_eq_none e] at hb
        cases hb
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ha
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by simpa only [List.length_map]),
        List.getElem?_map,hb,ha]
      rfl
    | succ i =>
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [List.length_map]; omega),
        List.length_map,show i*t.length+t.length+j-t.length = i*t.length+j by omega]
      exact ih i ha

theorem get (a b : Fin m) (j : Fin q) : (jobs m q).get (index a b j) = ((a,b),j) := by
  have row := product (List.finRange m) (List.finRange m) a.val b.val a b (by simp) (by simp)
  have e := product (Tables.Layer.pairs m) (List.finRange q)
    (a.val*(List.finRange m).length+b.val) j.val (a,b) j row (by simp)
  rw [List.length_finRange,List.length_finRange] at e
  exact Option.some.inj ((List.getElem?_eq_getElem (index a b j).isLt).symm.trans e)

variable {α : Type} {Γ : Context α} {m q : α → ℕ}

theorem entry {w : ∀ i, Id (m i) (q i) → Bits} (hm : Num Γ m) (hq : Num Γ q)
    (a b : ∀ i, Fin (m i)) (j : ∀ i, Fin (q i))
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (hj : Num Γ (fun i => (j i).val))
    (hw : Word Γ (fun i => frames (w i) (jobs (m i) (q i)))) :
    Word Γ (fun i => w i ((a i,b i),j i)) :=
  (Labelled.Interpreter.Frames.member hw (fun i => index (a i) (b i) (j i))
    ((((ha.mul hm).add hb).mul hq).add hj)).congr
    (fun i => congrArg (w i) (get (a i) (b i) (j i)))

end Triples


end GI.Quartic.TableRAM.Primitive.Abelian

