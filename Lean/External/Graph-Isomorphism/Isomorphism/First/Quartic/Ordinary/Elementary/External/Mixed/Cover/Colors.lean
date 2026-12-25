module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Listed
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Array

@[expose] public section

/-!
# Observing color fibers and letter flags in the displayed layout
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.Position.Batches Local
open GI.RAM.First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

def letters (a : Task) : Finset (board a).X :=
  Finset.univ.filter fun x => a.N.A.letter (a.N.A.color x)

theorem mem_letters (a : Task) (x : (board a).X) :
    x ∈ letters a ↔ a.N.A.letter (a.N.A.color x) := by
  simp [letters]

abbrev fiber (a : Task) (j : Fin (board a).n) :=
  a.N.A.fiber (a.N.A.color ((board a).slot j))

def fibers (a : Task) : List Bits :=
  List.ofFn fun j => (board a).code (fiber a j)

structure Colors (Γ : Context α) (a : α → Task) : Prop where
  flags : Shown Γ (board ∘ a) (fun i => letters (a i))
  rows : Archive.Records Γ id (fibers ∘ a)

theorem colors (hn : Num Γ (fun i => (board (a i)).n))
    (hf : Num (Γ.bindFin fun i => (board (a i)).n)
      (fun z => bit ((a z.1).N.A.letter ((a z.1).N.A.color ((board (a z.1)).slot z.2)))))
    (hc : Shown (Γ.bindFin fun i => (board (a i)).n) (fun z => board (a z.1))
      (fun z => fiber (a z.1) z.2)) : Colors Γ a := by
  refine ⟨Shown.make (A := board ∘ a) (I := fun i => letters (a i)) hn ?_,
    Archive.array (Γ := Γ) (f := id) (xs := fun i j => (board (a i)).code (fiber (a i) j)) hn hc⟩
  exact hf.congr fun _ => congrArg bit (propext (mem_letters ..).symm)

namespace Colors

variable (h : Colors Γ a)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Colors Δ (a ∘ e) :=
  ⟨h.flags.pull e k he,h.rows.pull e k he⟩

theorem liftFin (n : α → ℕ) : Colors (Γ.bindFin n) (a ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem letter (j : ∀ i, Fin (board (a i)).n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit ((a i).N.A.letter ((a i).N.A.color ((board (a i)).slot (j i))))) :=
  (Shown.atSlot (I := fun i => letters (a i)) h.flags j hj).congr
    fun _ => congrArg bit (propext (mem_letters ..))

theorem row (j : ∀ i, Fin (board (a i)).n) (hj : Num Γ (fun i => (j i).val)) :
    Shown Γ (board ∘ a) (fun i => fiber (a i) (j i)) :=
  Archive.Records.index (Γ := Γ) (f := id) (n := fun i => (board (a i)).n)
    (xs := fun i j => (board (a i)).code (fiber (a i) j)) h.rows j hj

theorem same (j k : ∀ i, Fin (board (a i)).n) (hj : Num Γ (fun i => (j i).val))
    (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit ((a i).N.A.color ((board (a i)).slot (k i)) =
      (a i).N.A.color ((board (a i)).slot (j i)))) :=
  (Shown.atSlot (h.row j hj) k hk).congr fun _ =>
    congrArg bit (propext (GI.Position.Batches.Mixed.Layout.mem_fiber ..))

end Colors

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

