module

public import GIMachine.Quartic.Affine.Height.Local
public import GIReduce.Bound.Height.Rows.Numbering

@[expose] public section

/-!
# Counting the active simple positions

Each retained local projection contributes one axis. The number of
positions of either parity is a sum of its indicator over the actual
slot and factor indices. In particular no auxiliary list of the
letters in the simple factors is needed to count positions.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Faithful GI.Height.Compute GI.Vector.Affine.Search

section

variable {d : ℕ} {j : Internal d} (F : Ordinary.Frame j) (b : Bool)

theorem count_eq :
    F.positionCount b = ∑ i : Fin F.m, ∑ t : (F.factors i).Index, bit (F.axisLate ⟨i, t⟩ = b) := by
  calc
    F.positionCount b = Nat.card (F.Active b) := F.positionCount_eq b
    _ = ∑ x : F.Axis, bit (F.axisLate x = b) := by
      rw [Nat.card_eq_fintype_card]
      unfold Ordinary.Frame.Active
      rw [Fintype.card_subtype]
      have eq (x : F.Axis) : bit (F.axisLate x = b) = if F.axisLate x = b then 1 else 0 := by
        simp [bit]
      simp only [eq, Finset.sum_boole, Nat.cast_id]
    _ = _ := by
      change ∑ x : Σ i : Fin F.m, (F.factors i).Index, bit (F.axisLate x = b) = _
      rw [Fintype.sum_sigma]

end

variable {α : Type} {Γ : Context α} {d : α → ℕ} {j : ∀ i, Internal (d i)}
    (o : Operations) (F : ∀ i, Ordinary.Frame (j i))

section Slot

variable (a : ∀ i, Fin (F i).m) (hn : Num Γ (fun i => (j i).degree))
    (hr : Local Γ F (fun i => (F i).roots)) (hk : Local Γ F (fun i => (F i).localKernel (a i)))

include o hn hr hk

theorem factorRoots :
    Shown Γ (fun i => domain (query (F i) (a i)))
      (fun i => ((F i).filtration (a i)).roots) :=
  roots (fun i => query (F i) (a i)) ((shown_iff F _).mpr (witness o F a hn hr hk))

theorem factorData :
    Visible Γ (fun i => domain (query (F i) (a i)))
      (fun i => ((F i).filtration (a i)).roots) (fun i => ((F i).factors (a i)).maps) :=
  projections (fun i => query (F i) (a i)) hn ((shown_iff F _).mpr hk)
    ((shown_iff F _).mpr (witness o F a hn hr hk)) o.enumerate

theorem axisLate :
    Num (Γ.bindFin fun i => ((F i).factors (a i)).maps.length)
      (fun z => bit ((F z.1).axisLate ⟨a z.1, z.2⟩ = true)) :=
  later (fun i => query (F i) (a i)) hn ((shown_iff F _).mpr hk)
    ((shown_iff F _).mpr (witness o F a hn hr hk)) o.enumerate o.rate

end Slot

variable (hn : Num Γ (fun i => (j i).degree)) (hr : Local Γ F (fun i => (F i).roots))

include o hn hr

theorem perSlot (a : ∀ i, Fin (F i).m) (hk : Local Γ F (fun i => (F i).localKernel (a i)))
    (b : Bool) :
    Num Γ (fun i => ∑ t : ((F i).factors (a i)).Index, bit ((F i).axisLate ⟨a i, t⟩ = b)) := by
  have hp := factorData o F a hn hr hk
  have ht := axisLate o F a hn hr hk
  exact Num.sumFin (n := fun i => ((F i).factors (a i)).maps.length) hp.count
    (f := fun i t => bit ((F i).axisLate ⟨a i, t⟩ = b)) (flag ht b)

theorem positionCount (hm : Num Γ (fun i => (F i).m))
    (hk : Local (Γ.bindFin fun i => (F i).m) (fun z => F z.1)
      (fun z => (F z.1).localKernel z.2)) (b : Bool) :
    Num Γ (fun i => (F i).positionCount b) := by
  let m := fun i => (F i).m
  have h := perSlot o (fun z : Σ i, Fin (m i) => F z.1) (hn.liftFin m) (hr.liftFin m)
    Sigma.snd hk b
  exact (Num.sumFin hm (f := fun i a => ∑ t : ((F i).factors a).Index,
    bit ((F i).axisLate ⟨a, t⟩ = b)) h).congr fun i => (count_eq (F i) b).symm

end GI.RAM.First.Quartic.Inflation.Affine.Height
