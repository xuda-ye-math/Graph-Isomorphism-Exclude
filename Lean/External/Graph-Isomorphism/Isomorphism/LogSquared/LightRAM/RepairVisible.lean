module

public import Isomorphism.LogSquared.LightRAM.RepairPatch

@[expose] public section

/-!
# Passing the relaxed and selected subgroups between numberings

The ambient and actual permutations have the same columns. The
projection to the point action is taken only after membership has
been restricted to the current subgroup.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

variable {aux : GI.RAM.Auxiliary.SingleExponential.Solver} {α β : Type} {Γ : Formula.Context α} {t : α → Patch}

namespace Data

variable (h : Data aux Γ t)
include h

theorem pull {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j z, Δ.val (r j) z = Γ.val j (e z)) : Data aux Δ (fun z => t (e z)) :=
  ⟨h.visible.pull e r he,h.coset.pull e r he⟩

theorem liftFin (k : α → ℕ) : Data aux (Γ.bindFin k) (fun z => t z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem degree : Num Γ (fun i => (t i).x.x.width) := h.visible.total
theorem width : Num Γ (fun i => (t i).x.B.b) := h.visible.width

theorem card : Num Γ (fun i => Fintype.card (t i).x.B.P) :=
  h.width.congr fun i =>
    ((Fintype.card_congr (t i).v).trans (Fintype.card_fin _)).symm

theorem gens : PermList Γ (fun i => (t i).s.map (t i).u) := by
  have ht := (Pullback.parts (fun i => (t i).x.act) (fun i => (t i).z) h.degree h.coset).1
  apply Word.congr ht
  intro i
  exact congrArg (Codec.permutation _).list.put
    (SelectionRAM.internal_numbered (t i).x.act (t i).z.generators).symm

theorem rep : Scan.Table Γ (fun i => (t i).x.act (t i).z.rep) :=
  (Pullback.parts (fun i => (t i).x.act) (fun i => (t i).z) h.degree h.coset).2

theorem project : Convert Γ (fun i => (t i).u) (fun i => (t i).points) := by
  simp only [Patch.points_eq]
  exact h.visible.project.comp (fun i => (t i).inclusion)

theorem extend : Convert Γ (fun i => (t i).points) (fun i => (t i).u) := by
  simp only [Patch.points_eq]
  exact h.visible.extend.comp (fun i => (t i).inclusion)

theorem selected : PermList Γ (fun i => (t i).C.generators.map (t i).u) :=
  SelectionRAM.selectOrdered (fun i => (t i).x.N) (fun i => (t i).x.B.v)
    h.visible.exposed h.visible.threshold (fun i => (t i).z) h.coset h.visible.ordered
    (fun i => (t i).x.B.ht) (fun i => ((t i).x.z.size.trans (t i).x.A.W.depth))

theorem selected_inner :
    PermList Γ (fun i => (internal (t i).C.generators).map (t i).w) := by
  apply Word.congr h.selected
  intro i
  exact congrArg (Codec.permutation _).list.put
    (SelectionRAM.internal_numbered (t i).u (t i).C.generators).symm

theorem tail (r : ∀ i, (t i).S) (hr : Scan.Table Γ (fun i => (t i).u (r i))) :
    Scan.Table Γ (fun i => (t i).x.amb ((t i).tail (r i))) :=
  SelectionRAM.table_mul (fun i => (t i).x.act) (fun i => (t i).p (r i))
    (fun i => (t i).z.rep) h.degree hr h.rep

end Data
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair
