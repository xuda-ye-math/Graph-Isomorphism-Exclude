module

public import GIMachine.First.Wreath.ProjectionWord

@[expose] public section

/-!
# Row emission in the numbered wreath representation

All read accessors below use zero-based domain positions. Only the
final output marker for a permutation value is one-based.
-/

namespace GI.RAM.First.Blocks

open GI.Faithful Formula

variable {G : Type} [Group G] {d s q : ℕ}

theorem emit_congr {n : ℕ} {f g : ℕ → Bits} (h : ∀ i : Fin n, f i.val = g i.val) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  rw [List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left (fun i hi => h ⟨i,List.mem_range.mp hi⟩))

theorem emit_fin {n : ℕ} {f : ℕ → Bits} {g : Fin n → Bits} (h : ∀ i : Fin n, f i.val = g i) :
    (List.range n).flatMap f = (List.finRange n).flatMap g := by
  have e := Meet.produce_list f (List.finRange n) g (by
    intro i
    simpa using h ((List.finRange n).get i))
  rwa [List.length_finRange] at e

theorem emit_product (q s : ℕ) (f : ℕ → Bits) :
    (List.range (q*s)).flatMap f =
      (List.range q).flatMap (fun i => (List.range s).flatMap (fun j => f (s*i+j))) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,List.range_add,List.flatMap_append,List.flatMap_map,ih,
      List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.mul_comm q s]

def emit (s q : ℕ) (outer : ℕ → ℕ) (base : ℕ → ℕ → ℕ) :=
  Codec.nat.put (q+q*s) ++ ((List.range q).flatMap (fun i => Codec.nat.put (outer i + 1)) ++
    (List.range q).flatMap (fun i => (List.range s).flatMap (fun j =>
      Codec.nat.put (q+(s*outer i + base (outer i) j)+1))))

theorem emit_eq (R : Numbered d s G) (z : Wreath G (Fin q)) (outer : ℕ → ℕ)
    (base : ℕ → ℕ → ℕ) (ho : ∀ i : Fin q, outer i.val = (z.outer i).val)
    (hb : ∀ (i : Fin q) (j : Fin s), base i.val j.val = (R.action (z.base i) j).val) :
    emit s q outer base = (Codec.permutation (q+q*s)).put (number R q z) := by
  let value i := if h : i < q+q*s then (number R q z ⟨i,h⟩).val+1 else 0
  have hv (i : Fin (q+q*s)) : value i.val = (number R q z i).val+1 := dite_eq_left i.isLt
  rw [← Meet.writeRow_eq value _ hv,Meet.writeRow,emit,List.range_add,
    List.flatMap_append,List.flatMap_map,emit_product]
  apply congrArg (List.append _)
  apply congrArg₂ List.append
  · apply emit_congr
    intro i
    have e := hv (top s i)
    rw [number_top,top_val,top_val] at e
    rw [e,ho]
  · apply emit_congr
    intro i
    apply emit_congr
    intro j
    have e := hv (point i j)
    rw [number_point,point_val,point_val] at e
    rw [e,ho,hb]

theorem emit_word {α : Type} {Γ : Context α} {s q : α → ℕ} {o : α → ℕ → ℕ}
    {b : α → ℕ → ℕ → ℕ} (hs : Num Γ s) (hq : Num Γ q)
    (ho : Num Γ.bind (fun z => o z.1 z.2))
    (hb : Num Γ.bind.bind (fun z => b z.1.1 (o z.1.1 z.1.2) z.2)) :
    Word Γ (fun x => emit (s x) (q x) (o x) (b x)) := by
  have first := Word.tabulate' hq (ho.add (Num.const _ 1)).put
  have second := Word.tabulate' hq (Word.tabulate' hs.lift
    ((hq.lift.lift.add ((hs.lift.lift.mul ho.lift).add hb)).add (Num.const _ 1)).put)
  exact (hq.add (hq.mul hs)).put.append (first.append second)

end GI.RAM.First.Blocks
