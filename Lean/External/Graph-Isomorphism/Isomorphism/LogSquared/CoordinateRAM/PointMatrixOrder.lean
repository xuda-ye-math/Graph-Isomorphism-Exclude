module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairOrder
public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixRead

@[expose] public section

/-! # Vector enumeration preserves tuple order under a change of coordinate labels -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Wide.Wire.CoordinatePlay.PointBoard
variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    {k : ℕ} (s : CoverTable F) (e : Fin k ≃ I)

omit [Fintype F] [DecidableEq F] [DecidableEq I] in
theorem stable_reindex (A : Matrix I I F) (v : Fin k → F) (t : Bool) :
    stable A (v ∘ e.symm) t ↔ stable ((Matrix.reindex e e).symm A) v t := by
  unfold stable
  rw [← e.forall_congr_right]
  apply forall_congr'
  intro i
  rw [← Equiv.sum_comp e]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem ranked_order {H : Type} (l : List H) (A : H → Matrix I I F) :
    ranked l A (vectorOrder s e).rows =
      ranked l (fun h => (Matrix.reindex e e).symm (A h)) (tuples s.rows k) := by
  funext b c t
  rw [vector_rows]
  apply propext
  unfold ranked
  apply exists_congr
  intro j
  apply and_congr_right'
  constructor
  · rintro ⟨i,hi,p⟩
    refine ⟨i.cast (List.length_map _),hi,?_⟩
    simp only [List.get_eq_getElem,List.getElem_map] at p
    exact (stable_reindex e _ _ t).mp p
  · rintro ⟨i,hi,p⟩
    refine ⟨i.cast (List.length_map _).symm,hi,?_⟩
    simp only [List.get_eq_getElem,List.getElem_map]
    exact (stable_reindex e _ _ t).mpr p

end GI.LogSquared.Wide.Wire.ModelPlay
end
