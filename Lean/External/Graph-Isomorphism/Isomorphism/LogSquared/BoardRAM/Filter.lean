module

public import Isomorphism.LogSquared.BoardRAM.Directory

@[expose] public section

/-! # Index a filtered list without assuming its length is positive -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

namespace Filter
variable {X : Type} (l : List X) (p : X → Prop) [DecidablePred p]

def kept : List (Subtype p) := l.filterMap (fun x => if h : p x then some ⟨x,h⟩ else none)

theorem nodup (h : l.Nodup) : (kept l p).Nodup := by
  apply List.Nodup.filterMap _ h
  intro a b z ha hb
  split at ha <;> simp only [Option.mem_def,Option.some.injEq,reduceCtorEq] at ha
  split at hb <;> simp only [Option.mem_def,Option.some.injEq,reduceCtorEq] at hb
  exact (congrArg Subtype.val ha).trans (congrArg Subtype.val hb).symm

theorem length : (kept l p).length = ∑ i : Fin l.length, bit (p (l.get i)) := by
  induction l with
  | nil => simp [kept]
  | cons x l ih =>
    erw [Fin.sum_univ_succ (fun i : Fin (l.length+1) => bit (p ((x :: l).get i)))]
    change _ = bit (p x) + ∑ i : Fin l.length, bit (p (l.get i))
    rw [← ih]
    by_cases hx : p x <;> simp [kept,hx,bit,Nat.add_comm]

theorem values (f : X → ℕ) :
    column (kept l p) (fun x => f x.val) = (List.finRange l.length).flatMap
      (fun i => if p (l.get i) then Codec.nat.put (f (l.get i)) else []) := by
  have aux (a : X → Bits) : (List.finRange l.length).flatMap (fun j => a (l.get j)) =
      l.flatMap a := by
    rw [← List.flatMap_map,← List.ofFn_eq_map,List.ofFn_get]
  rw [aux (fun x => if p x then Codec.nat.put (f x) else [])]
  clear aux
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold kept at *
    by_cases hx : p x
    · simp only [List.filterMap_cons,dite_eq_left hx,List.flatMap_cons,ite_eq_left hx,← ih]
      rfl
    · simp only [List.filterMap_cons,dite_eq_right hx,List.flatMap_cons,ite_eq_right hx,← ih]
      rfl

end Filter

end GI.LogSquared.Wide.Wire.ShortBoards
end
