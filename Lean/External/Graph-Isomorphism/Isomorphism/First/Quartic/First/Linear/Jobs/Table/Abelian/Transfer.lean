module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Prepare
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# Recovering an action from a synchronised list

The first action need not be faithful on the whole ambient group.
It suffices that equality on the generated subgroup determines the
second action. The element used in the proof is any preimage of the
given permutation within this subgroup.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]
    {n m : α → ℕ}

theorem transfer (f : ∀ i, G i →* Perm (n i)) (g : ∀ i, G i →* Perm (m i))
    (s : ∀ i, List (G i))
    (agree : ∀ i, ∀ x ∈ listGroup (s i), ∀ y ∈ listGroup (s i),
      f i x = f i y → g i x = g i y)
    (hn : Num Γ n) (hm : Num Γ m)
    (left : PermList Γ (fun i => (s i).map (f i)))
    (right : PermList Γ (fun i => (s i).map (g i)))
    (x : ∀ i, G i) (inside : ∀ i, x i ∈ listGroup (s i))
    (h : Scan.Table Γ (fun i => f i (x i))) :
    Scan.Table Γ (fun i => g i (x i)) := by
  have t := Atom.Lift.transfer_on f g s (fun i => [x i]) agree
    (fun i y hy => (List.mem_singleton.mp hy).symm ▸ inside i) hn hm left right
    ((PermList.empty n).cons h)
  apply Word.congr t.data
  intro i
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem relabel (f : ∀ i, G i →* Perm (n i)) (g : ∀ i, G i →* Perm (m i))
    (faithful : ∀ i, Function.Injective (f i)) (s : ∀ i, List (G i))
    (generated : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ n) (hm : Num Γ m)
    (left : PermList Γ (fun i => (s i).map (f i)))
    (right : PermList Γ (fun i => (s i).map (g i)))
    (x : ∀ i, G i) (h : Scan.Table Γ (fun i => f i (x i))) :
    Scan.Table Γ (fun i => g i (x i)) :=
  transfer f g s (fun i _ _ _ _ e => congrArg (g i) (faithful i e)) hn hm left right x
    (fun i => by rw [generated]; exact Subgroup.mem_top _) h

end GI.Quartic.TableRAM.Primitive.Abelian

