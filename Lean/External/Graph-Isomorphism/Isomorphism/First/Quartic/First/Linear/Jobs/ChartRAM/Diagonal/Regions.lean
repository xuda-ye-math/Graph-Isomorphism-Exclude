module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Copies
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Labels

@[expose] public section

/-!
# Incidence and action of the canonical parts

After grouping rows by kernel, a point belongs to a part if it
belongs to at least one of its rows. The two part columns of a
diagonal row are read from the representatives of its two tags.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

variable {α β : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {t : ∀ i, Linked.Input (d i) (m i) (s i) (k i) (n i) (G i) (Q i)}

namespace Data

variable (h : Data Γ t)
include h


theorem gatheredAt (j : ∀ i, Fin (k i)) (z : ∀ i, Fin (n i))
    (hj : Num Γ (fun i => (j i).val)) (hz : Num Γ (fun i => (z i).val)) :
    Num Γ (fun i => bit ((t i).regather.incidence (j i) (z i) = true)) := by
  have ht := h.liftFin k
  have hr := Num.finIndex Γ k
  have h₁ := sameIndex (Γ := Γ.bindFin k) (i := fun w => (t w.1).labeling.label w.2) (j := fun w => j w.1)
    (ht.label Sigma.snd hr) (hj.liftFin k)
  have h₂ := ht.incidenceAt Sigma.snd (fun w => z w.1) hr (hz.liftFin k)
  apply (bit_not (noneFin h.rowCount (p := fun i b =>
    (t i).labeling.label b = j i ∧ (t i).incidence b (z i) = true) (bit_and h₁ h₂))).congr
  intro i
  simp only [Linked.Input.regather,List.any_eq_true,List.mem_finRange,true_and,
    Bool.and_eq_true,decide_eq_true_eq,not_forall,not_not]

theorem regather : Data Γ (fun i => (t i).regather) := by
  refine ⟨h.parameter,h.degree,h.topDegree,h.rowCount,h.pointCount,h.cover,h.top,h.numbered,
    h.labelAction,h.points,h.source,h.target,?_⟩
  let l := fun z : Σ i, Fin (k i) => n z.1
  apply square (f := fun i => (t i).regather.incidence) h.rowCount h.pointCount
  exact ((h.liftFin k).liftFin l).gatheredAt (fun z => z.1.2) Sigma.snd
    ((Num.finIndex Γ k).liftFin l) (Num.finIndex (Γ.bindFin k) l)

end Data

variable {x : ∀ i, Linked.Paired (d i) (m i) (s i) (k i) (n i) (G i) (Q i)}

namespace PairData

variable (h : PairData Γ x)
include h


theorem regions : Regions Γ (fun i => (x i).parts) := by
  refine ⟨h.rowCount,h.sides.rowCount,?_,?_⟩
  · apply (h.sides.liftFin k).label (fun z => Twin.tag 0 z.2)
    exact (Num.finIndex Γ k).add ((h.rowCount.liftFin k).mul (Num.const _ 0))
  apply (h.sides.liftFin k).label (fun z => Twin.tag 1 z.2)
  exact (Num.finIndex Γ k).add ((h.rowCount.liftFin k).mul (Num.const _ 1))

theorem partAction :
    PermList Γ (fun i => (x i).numbered.gens.map (x i).parts.action.toPerm) :=
  h.sides.labelAction

end PairData
end GI.RAM.Quartic.Focus

