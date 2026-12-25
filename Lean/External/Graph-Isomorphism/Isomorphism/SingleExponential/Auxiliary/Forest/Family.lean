module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Local
public import GIReduce.Auxiliary.SingleExponential.Forest.Order

@[expose] public section

/-!
# Ordered families of displayed masks

Members carry erased certificates. Their visible entries are the same
mask records in both the untyped list and its certified copy. Unions
are computed bitwise in the common input numbering.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open First.Quartic.LabelScheme First.Affine.Chart.Letters TreeWire

variable {α : Type} {Γ : Context α} {q : α → Instance}

theorem collect (q : α → Instance) {X : α → Type}
    (s : ∀ i, Finset (X i)) (f : ∀ i, X i → Finset (q i).X)
    (hd : Num Γ (fun i => (q i).degree)) (l : ∀ i, List (X i))
    (h : Archive.Visible Γ (fun i a => (board (q i)).code (f i a)) l)
    (eq : ∀ i a, a ∈ l i ↔ a ∈ s i) :
    Cover.Shown Γ (fun i => board (q i)) (fun i => (s i).biUnion (f i)) := by
  let n := fun i => (q i).degree
  let m := fun z : Σ i, Fin (n i) => (l z.1).length
  let y := fun z : Σ i, Fin (m i) => q z.1.1
  have e := Archive.Visible.entries (Archive.Visible.liftFin h n)
  have t := Cover.Shown.atSlot (A := fun z => board (y z))
    (I := fun z => f z.1.1 ((l z.1.1).get z.2)) e (fun z => z.1.2)
    ((Num.finIndex Γ n).liftFin m)
  apply Cover.Shown.make hd
  apply (someEntry (l := fun z : Σ i, Fin (n i) => l z.1)
    (p := fun z a => (board (q z.1)).slot z.2 ∈ f z.1 a)
    ((Archive.Visible.count h).liftFin n) t).congr
  intro z
  simp only [eq,Finset.mem_biUnion]

abbrev Family (Γ : Context α) (q : α → Instance) (s : ∀ i, Finset (Finset (q i).X)) :=
  Cover.Roster Γ (fun i => board (q i)) (fun i => Order.list (q i) (s i))

namespace Family

variable {s : ∀ i, Finset (Finset (q i).X)}

theorem make (hs : Num Γ (fun i => (q i).degree)) (hb : Num Γ (fun i => 2^(q i).degree))
    (test : Num (Γ.bindFin fun i => (allMasks (q i)).length)
      (fun z => bit ((allMasks (q z.1)).get z.2 ∈ s z.1))) : Family Γ q s :=
  Archive.Visible.filter (Cover.enumerate (A := fun i => board (q i)) hs hb)
    (fun i r => decide (r ∈ s i)) (test.congr fun _ => by rw [decide_eq_true_eq]; rfl)

variable (h : Family Γ q s)
include h

theorem typed : Archive.Visible Γ (fun i r => (board (q i)).code (Subtype.val r))
    (fun i => Order.entries (q i) (s i)) := by
  apply Word.congr h
  intro i
  dsimp only
  rw [List.map_id,List.map_id,← Order.forget,List.map_map]
  rfl

theorem member (u : ∀ i, Finset (q i).X) (hu : Cover.Shown Γ (fun i => board (q i)) u) :
    Num Γ (fun i => bit (u i ∈ s i)) :=
  (inList q _ h u hu).congr fun _ => congrArg bit (propext (Order.mem _ _ _))

theorem union (hd : Num Γ (fun i => (q i).degree)) :
    Cover.Shown Γ (fun i => board (q i)) (fun i => (s i).biUnion id) :=
  collect q s (fun _ => id) hd _ h (fun _ => Order.mem _ _)

end Family
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
