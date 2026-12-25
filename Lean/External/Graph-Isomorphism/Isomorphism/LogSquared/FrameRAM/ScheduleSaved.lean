module

public import Isomorphism.LogSquared.FrameRAM.ScheduleKeys

@[expose] public section

/-! # Save each certified response at its own position, including repeated requests -/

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


variable {K L : Type} {R : K → Type} (f : ∀ q, R q → L) (l : List K)
    (u : ∀ j : Fin l.length, R (l.get j))

def saved : Query.Saved f id l where
  data := List.ofFn fun j : Fin l.length => (l.get j, f _ (u j))
  keys := by
    rw [List.map_ofFn]
    simpa only [Function.comp_def] using (List.ofFn_get l)
  valid := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨u i,rfl⟩

variable {X Y : α → Type} {T : ∀ i, X i → Type}
    (store : ∀ i q, T i q → Y i) (xs : ∀ i, List (X i))
    (r : ∀ i (j : Fin (xs i).length), T i ((xs i).get j))
    (v : ∀ i, X i → Bits) (w : ∀ i, Y i → Bits)

theorem stored (hv : Archive.Visible Γ v xs)
    (hw : Word (Γ.bindFin fun i => (xs i).length)
      (fun z => w z.1 (store z.1 _ (r z.1 z.2)))) :
    Archive.Visible Γ (fun i a => Replay.wrap (v i a.1) ++ w i a.2)
      (fun i => (saved (store i) (xs i) (r i)).data) := by
  let l := fun i => List.finRange (xs i).length
  let f := fun i (j : Fin (xs i).length) => ((xs i).get j, store i _ (r i j))
  have a := (Replay.wrapping hv.entries).append hw
  refine Archive.Visible.congr (l := fun i => (l i).map (f i)) ?_ ?_
  · refine Archive.map l f (hv.count.congr fun _ => List.length_finRange.symm) ?_
    let e := fun z : Σ i, Fin (l i).length =>
      (⟨z.1,(l z.1).get z.2⟩ : Σ i, Fin (xs i).length)
    apply a.pull e id
    rintro (_|j) z
    · simp only [e,l,List.get_eq_getElem,List.getElem_finRange]
      rfl
    rfl
  · intro i
    exact List.ofFn_eq_map.symm

end Schedule

end GI.LogSquared.FrameRAM
end
