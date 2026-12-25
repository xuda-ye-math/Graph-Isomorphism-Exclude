module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Input
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Support

@[expose] public section

/-!
# Canonical labels of the side rows

The source and target kernels are compared in the faithful cover.
The label of a row is the first row with the same kernel. The
quotient acts on these representatives and fixes unused indices.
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


theorem rowGens (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => ((t i).rowGens (j i)).map (t i).cover) :=
  h.fix _ h.cover _ (h.row j hj)

theorem equalRows (j b : ∀ i, Fin (k i))
    (hj : Num Γ (fun i => (j i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Num Γ (fun i => bit ((t i).equalRows (j i) (b i) = true)) := by
  have s := h.rowGens j hj
  have r := h.rowGens b hb
  apply (bit_and (s.included r h.degree) (r.included s h.degree)).congr
  intro i
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective (t i).faithful,
    Subgroup.map_le_map_iff_of_injective (t i).faithful,← le_antisymm_iff,
    Input.rowGens_eq,Input.rowGens_eq,(t i).detects]

theorem label (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((t i).labeling.label (j i)).val) := by
  let p := fun i b => (t i).equalRows (j i) b = true
  have hp := (h.liftFin k).equalRows (fun z => j z.1) Sigma.snd (hj.liftFin k)
    (Num.finIndex Γ k)
  refine firstFin h.rowCount (p := p) hp (fun i => (t i).labeling.label (j i)) ?_ ?_
  · intro i
    exact ((t i).detects _ _).mpr ((t i).S.first_kernel (t i).equalRows (t i).detects (j i))
  intro i b hlt hb
  have hx : b ∈ Linked.System.peers (t i).equalRows (j i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  have he : (t i).labeling.label (j i) ≤ b := Finset.min'_le _ b hx
  exact (Nat.not_le.mpr hlt) he

theorem labelAction :
    PermList Γ (fun i => (t i).numbered.gens.map (t i).labeling.action.toPerm) := by
  let l := fun i => (t i).numbered.gens
  let u := fun i => (l i).length
  let s := fun z : Σ i, Fin (u i) => k z.1
  let a := fun z : Σ i, Fin (u i) => (l z.1).get z.2
  let b := fun z : Σ z, Fin (s z) => (t z.1.1).S.rows.toPerm (a z.1) z.2
  have hi := Num.finIndex (Γ.bindFin u) s
  have hx := Atom.Probe.entries (l := l) (f := fun i => (t i).S.rows.toPerm) h.rows h.rowCount
  have hb : Num ((Γ.bindFin u).bindFin s) (fun z => (b z).val) :=
    (hx.liftFin s).apply (j := Sigma.snd) hi
  let H := (h.liftFin u).liftFin s
  apply Atom.Probe.mapTables (l := l) (fun i => (t i).labeling.action.toPerm)
    (h.rows.count.congr fun _ => List.length_map _)
  apply Scan.table (h.rowCount.liftFin u)
  apply ((H.label Sigma.snd hi).iteEq hi (H.label b hb) hi).congr
  intro z
  simp only [Fin.val_inj]
  change (if (t z.1.1).labeling.label z.2 = z.2 then
      ((t z.1.1).labeling.label (b z)).val else z.2.val) =
    (if (t z.1.1).labeling.label z.2 = z.2 then
      (t z.1.1).labeling.label (b z) else z.2).val
  split <;> rfl

end Data
end GI.RAM.Quartic.Focus

