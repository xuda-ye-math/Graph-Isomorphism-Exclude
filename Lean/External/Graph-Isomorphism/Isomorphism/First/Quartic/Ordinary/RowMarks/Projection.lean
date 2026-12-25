module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Witness

@[expose] public section

/-!
# Generator tables on the common witness

Read the witness slice once, then express its generators in the local
witness at the requested slot. The two faithful actions are literally
the same permutations of the original cover, so paired lifting gives
the simple images in the original generator order.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine.Height

section

variable {d : ℕ} {j : Internal d} (F : Frame j) (a : F.Axis) (l : List F.Total)

theorem local_map :
    (l.map (F.localize a.1)).map (domain (query F a.1)).act = l.map (total F).act := by
  erw [List.map_map]
  exact List.map_congr_left (fun g _ => localized F a g)

theorem local_image :
    (l.map (F.localize a.1)).map (action ((F.factors a.1).item a.2)) =
      l.map (action (simple F a)) := by
  rw [List.map_map]
  exact List.map_congr_left (fun g _ => axis_eval F a g)

end

variable {α : Type} {Γ : Formula.Context α} {x : α → Layers.Input}
    (h : Layers.Given Γ x) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations)

include h hp o

theorem witness_data (hm : ∀ i, 0 < (x i).F.m) :
    Shown Γ (fun i => total (x i).F) (fun i => generators (x i).F) := by
  apply Word.congr (Layers.Visible.witnessSlice h hm hp o)
  exact fun i => congrArg (Codec.permutation _).list.put (generator_map (x i).F).symm

variable (a : ∀ i, (x i).F.Axis)
    (hk : Num Γ (fun i => (a i).1.val)) (ht : Num Γ (fun i => (a i).2.val))

include hk ht

theorem simple_data :
    Known Γ (fun i => total (x i).F) (fun i => generators (x i).F)
      (fun i => simple (x i).F (a i)) := by
  have hw := witness_data h hp o (fun i => (a i).1.pos)
  have e := projection h hp o a hk ht
  have hr := factor_roots h hp o (fun i => (a i).1) hk
  let l := fun i => (generators (x i).F).map ((x i).F.localize (a i).1)
  have hl : Shown Γ (fun i => domain (query (x i).F (a i).1)) l := by
    exact Word.congr hw (fun i =>
      congrArg (Codec.permutation _).list.put (local_map (x i).F (a i) _).symm)
  have he := e.transfer (fun i => ((x i).F.filtration (a i).1).roots_eq) h.size hr l hl
  exact ⟨e.degree, Word.congr he (fun i =>
    congrArg (Codec.permutation _).list.put (local_image (x i).F (a i) _))⟩

theorem test_data :
    Shown Γ (fun i => total (x i).F) (fun i => testList (x i).F (a i)) := by
  have hw := witness_data h hp o (fun i => (a i).1.pos)
  exact (simple_data h hp o a hk ht).restrict (fun i => generated (x i).F) h.size hw
    (fun i => generators (x i).F) hw

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
