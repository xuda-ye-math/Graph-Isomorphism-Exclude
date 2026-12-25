module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Selected

@[expose] public section

/-!
# Addressing a position mask in either of the two rosters
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {A : α → Board}
    {I J : ∀ i, Finset (A i).X} {l : ∀ i, List (Finset (A i).X)}

theorem equalities (h : Roster Γ A l) (v : Shown Γ A I) :
    Num (Γ.bindFin (fun i => (l i).length))
      (fun z => bit ((l z.1).get z.2 = I z.1)) :=
  Shown.equal (Γ := Γ.bindFin (fun i => (l i).length)) (A := fun z => A z.1) (I := fun z => (l z.1).get z.2)
    (J := fun z => I z.1) (Archive.Visible.entries h) (v.liftFin (fun i => (l i).length))

theorem present (h : Roster Γ A l) (v : Shown Γ A I) :
    Num Γ (fun i => bit (I i ∈ l i)) := by
  have b := noneFin (p := fun i j => (l i).get j = I i)
    (Archive.Visible.count h) (equalities h v)
  apply (bit_not b).congr
  intro i
  simp only [not_forall,not_not,List.mem_iff_get]

theorem position (h : Roster Γ A l) (v : Shown Γ A I) (d : ∀ i, (l i).Nodup)
    (j : ∀ i, Fin (l i).length) (e : ∀ i, (l i).get (j i) = I i) :
    Num Γ (fun i => (j i).val) := by
  apply firstFin (p := fun i k => (l i).get k = I i)
    (Archive.Visible.count h) (equalities h v) j e
  intro i k lt hit
  exact (ne_of_lt lt) (congrArg Fin.val ((d i).get_inj_iff.mp (hit.trans (e i).symm)))

namespace Catalogue

variable (B : Board)

theorem all_mem (P : Finset B.X) : P ∈ B.all := by
  apply (GI.Tables.Subset.mem_choices _ B.d.full).mpr
  rw [GI.Position.Equalizer.Ordered.length]
  exact Finset.card_le_univ _

theorem distinct : B.all.Nodup :=
  GI.Tables.Subset.choices_nodup B.d.distinct _

def index (P : Finset B.X) : Fin B.all.length :=
  ⟨B.all.idxOf P,List.idxOf_lt_length_iff.mpr (all_mem B P)⟩

theorem atIndex (P : Finset B.X) : B.all.get (index B P) = P :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (all_mem B P))

theorem slot (h : Roster Γ A (fun i => (A i).all)) (v : Shown Γ A I) :
    Num Γ (fun i => (index (A i) (I i)).val) :=
  position h v (fun i => distinct (A i)) (fun i => index (A i) (I i))
    (fun i => atIndex (A i) (I i))

end Catalogue

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
