module

public import GIMachine.First.Quartic.Projection.Listed.Machine
public import GIMachine.First.Quartic.Projection.Listed.Spread.Matches
public import GIMachine.First.Quartic.LabelScheme.Domains
public import GIMachine.First.Direct.Mask.Majority

@[expose] public section

/-!
# Reading and splitting slot masks

Keep the order of the occupied slots when taking half of the set.
The formulas remain defined for an empty set or a singleton, so a
caller can select a branch without assuming that both halves occur.
-/

namespace GI.RAM.QuarticProjection.Listed.Spread

open Formula First First.Image First.Quartic.LabelScheme GI.Tables

variable {α : Type} {Γ : Context α} {q : α → ℕ}

theorem decode {I : ∀ a, Finset (Fin (q a))} (hi : Word Γ (fun a => mask (I a))) :
    SetWord Γ I := by
  have hq : Num Γ q := hi.length.congr fun _ => List.length_ofFn
  apply SetWord.make hq
  exact member (Γ := Γ.bindFin q) (q := fun z => q z.1) (I := fun z => I z.1)
    (hi.liftFin q) Sigma.snd (Num.finIndex Γ q)

theorem encode {I : ∀ a, Finset (Fin (q a))} (hq : Num Γ q) (hi : SetWord Γ I) :
    Word Γ (fun a => mask (I a)) :=
  Direct.Mask.bits (p := fun a j => j ∈ I a) hq
    ((hi.liftFin q).mem Sigma.snd (Num.finIndex Γ q))

theorem full (hq : Num Γ q) :
    Word Γ (fun a => mask (Finset.univ : Finset (Fin (q a)))) :=
  encode hq (SetWord.full hq)

variable (M : α → Model) (I : ∀ a, (M a).SetOfSlots)
    (hi : Word Γ (fun a => mask (I a)))

include hi

theorem card : Num Γ (fun a => (I a).card) := (decode hi).card

theorem single (hs : ∀ a, (I a).card = 1) :
    Num Γ (fun a => (Subset.Domain.single (I a) (hs a)).val) :=
  (decode hi).single hs

theorem halves :
    Word Γ (fun a => mask ((M a).half (I a))) ∧
    Word Γ (fun a => mask (I a \ (M a).half (I a))) := by
  let k := fun a => (M a).q
  have hq : Num Γ k := hi.length.congr fun _ => List.length_ofFn
  have roster := decode hi
  let l := fun a => (Faithful.Positions.numbers (k a)).inside (I a)
  let t := fun a => (I a).card / 2
  have low := (Atom.Pointwise.split_word (xs := fun a => (l a).map Fin.val) roster
    (Affine.Chart.Locate.Branch.half roster.card)).1
  have hit := SetWord.mem_entries (l := fun z : Σ a, Fin (k a) =>
    ((l z.1).map Fin.val).take (t z.1)) (low.liftFin k) _ (Num.finIndex Γ k)
  have left : SetWord Γ (fun a => (M a).half (I a)) := by
    apply SetWord.make hq (hit.congr ?_)
    intro z
    change bit (z.2.val ∈ ((l z.1).map Fin.val).take (t z.1)) =
      bit (z.2 ∈ ((l z.1).take (t z.1)).toFinset)
    simp only [←List.map_take,List.mem_map,Fin.val_inj,exists_eq_right,List.mem_toFinset]
  exact ⟨encode hq left,encode hq (SetWord.diff hq roster left)⟩

end GI.RAM.QuarticProjection.Listed.Spread
