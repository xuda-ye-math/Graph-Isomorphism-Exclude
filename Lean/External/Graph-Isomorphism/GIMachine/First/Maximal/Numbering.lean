module

public import GIMachine.First.Maximal.Equiv
public import GIMachine.First.Atom.Number

@[expose] public section

/-!
# Matching the recursive quotient order

The logical algorithm stores classes as quotient values. The
machine stores their sets of numbered members. Equalities between
these codes agree at every pair of positions, so deduplication
preserves both the length and the index of each class.
-/

noncomputable section

namespace GI.RAM.First.Atom.Maximal

open GI.Service GI.Tables

theorem same_positions {X Y Z : Type} [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : X → Z) (h : ∀ x y, f x = f y ↔ g x = g y) (l : List X) :
    (l.map f).dedup.length = (l.map g).dedup.length ∧
    ∀ y, (l.map f).dedup.idxOf (f y) = (l.map g).dedup.idxOf (g y) := by
  induction l with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons x l ih =>
    rw [List.map_cons,List.map_cons]
    have hx : f x ∈ l.map f ↔ g x ∈ l.map g := by
      simp only [List.mem_map,h]
    by_cases hm : f x ∈ l.map f
    · rw [List.dedup_cons_of_mem hm,List.dedup_cons_of_mem (hx.mp hm)]
      exact ih
    rw [List.dedup_cons_of_notMem hm,List.dedup_cons_of_notMem (mt hx.mpr hm)]
    refine ⟨congrArg Nat.succ ih.1,fun y => ?_⟩
    by_cases hy : f x = f y
    · rw [List.idxOf_cons_eq _ hy,List.idxOf_cons_eq _ ((h _ _).mp hy)]
    rw [List.idxOf_cons_ne _ hy,List.idxOf_cons_ne _ (mt (h _ _).mpr hy),ih.2]

variable (v : View) (P : Partition v.D)

def numbered : Setoid (Fin v.n) where
  r i j := P.r (v.e.symm i) (v.e.symm j)
  iseqv := ⟨fun _ => P.r.refl _,P.r.symm,P.r.trans⟩

instance numberedDec : DecidableRel (numbered v P).r :=
  fun i j => P.dec (v.e.symm i) (v.e.symm j)

theorem labels :
    BlockIndex.count (numbered v P) = Fintype.card (Quotient P.r) ∧
    List.ofFn (First.Maximal.parent (numbered v P)) =
      v.D.points.map (fun x => P.points.idxOf (Quotient.mk P.r x)) := by
  let r := numbered v P
  let f := BlockIndex.code r ∘ v.e
  have eq (x y : v.X) : f x = f y ↔ Quotient.mk P.r x = Quotient.mk P.r y := by
    rw [show f x = BlockIndex.code r (v.e x) from rfl,
      show f y = BlockIndex.code r (v.e y) from rfl,BlockIndex.code_eq,Quotient.eq]
    change P.r (v.e.symm (v.e x)) (v.e.symm (v.e y)) ↔ P.r x y
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have h := same_positions f (Quotient.mk P.r) eq v.D.points
  have hd : (v.D.points.map f).dedup = BlockIndex.distinct r := by
    rw [BlockIndex.distinct,BlockIndex.labels,← v.order,List.map_map]
  rw [hd] at h
  refine ⟨h.1.trans (View.list_size P.points (List.nodup_dedup _) P.covers),?_⟩
  rw [List.ofFn_eq_map,← v.order,List.map_map]
  exact congrArg (fun f => v.D.points.map f) (funext h.2)

end GI.RAM.First.Atom.Maximal
