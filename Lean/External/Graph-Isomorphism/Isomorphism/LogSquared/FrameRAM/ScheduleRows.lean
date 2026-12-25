module

public import Isomorphism.LogSquared.FrameRAM.ScheduleCode

@[expose] public section

/-! # Materialize both nested loops with their empty branches -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks
namespace Schedule


variable {F H : α → Type} [∀ i, Field (F i)] [∀ i, Group (H i)]
    {k n : α → ℕ} (D : ∀ i, Centers (F i) (H i) (Fin (k i)))
    [∀ i j l, DecidableEq (Iso (D i) j l)] (s : ∀ i, List (H i))
    (P : ∀ i, Shape (Fin (k i))) (v : ∀ i, H i → Perm (n i))

def Lines (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ r t : ∀ i, Fin (k (e i)), Num Δ (fun i => (r i).val) → Num Δ (fun i => (t i).val) →
      Archive.Visible Δ (fun i => code (k := k (e i)) (v (e i)))
        (fun i => pair (D (e i)) (s (e i)) (P (e i)) (r i) (t i))

variable (hk : Num Γ k) (h : Lines D s P v Γ)
include hk h in
theorem rows :
    Archive.Visible Γ (fun i => code (k := k i) (v i))
      (fun i => calls (D i) (s i) (P i) (List.finRange (k i))) := by
  let l := fun i => List.finRange (k i)
  let m := fun i => (l i).length
  have hm : Num Γ m := hk.congr fun _ => List.length_finRange.symm
  have index : Num (Γ.bindFin m) (fun z => ((l z.1).get z.2).val) :=
    (Num.finIndex Γ m).congr fun _ => by simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  refine Archive.flatMap (Γ := Γ) (f := fun i => code (k := k i) (v i)) l (fun i r => (l i).flatMap (pair (D i) (s i) (P i) r)) hm ?_
  refine Archive.flatMap (Γ := Γ.bindFin m) (f := fun z => code (k := k z.1) (v z.1)) (fun z => l z.1)
    (fun z => pair (D z.1) (s z.1) (P z.1) ((l z.1).get z.2)) (hm.liftFin m) ?_
  exact h (Δ := (Γ.bindFin m).bindFin fun z => m z.1) (e := fun z => z.1.1) ⟨fun j => some (some j),fun _ _ => rfl⟩
    (fun z => (l z.1.1).get z.1.2) (fun z => (l z.1.1).get z.2)
    (index.liftFin (fun z => m z.1)) ((Num.finIndex (Γ.bindFin m) (fun z => m z.1)).congr fun _ => by
      simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast])

end Schedule

end GI.LogSquared.FrameRAM
end
