module

public import Isomorphism.First.Quartic.Projection.Inflation.Chief.View
public import GIMachine.First.Affine.Chart.Number.Action
public import GIMachine.First.Affine.Chart.Points

@[expose] public section

/-!
# Computing the numbered action from an ambient permutation

All factors share the same table lookup on the first copy. To obtain
the permutation of a group element we evaluate the right action by
its inverse.
-/

namespace GI.RAM.QuarticProjection.Inflation.Chief.View

open GI.Tables.Fixed GI.Tables.Label.Columns Formula First First.Affine.Chart

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {x : ∀ i, Joint.Section (d i) (s i) (G i)} (h : View Γ x)
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (x i).base.action (g i)))

include h hg

theorem value (u : ∀ i, Fin (degree (x i))) (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => ((points (x i)).act (u i) (g i)).val) := by
  let j := fun i => column (u i)
  obtain ⟨hj,hy⟩ := coordinates u h.order hu
  obtain ⟨hd,hr⟩ := h.route g hg j hj
  have hp := Number.sectionAction x (fun i => (x i).seed) h.size h.lower h.roots h.order
    (fun i => normalizer (x i) (j i) (g i)) hr (fun i => fixed (x i) (j i) (g i))
  apply (tagged h.order (fun i => dest (x i) (j i) (g i)) hd _
    (hp.apply (j := fun i => point (u i)) hy)).congr
  intro i
  exact congrArg Fin.val ((action_point (x i) (j i) (point (u i)) (g i)).symm.trans
    (congrArg (fun y => (points (x i)).act y (g i)) (tag_point _)))

theorem table : Scan.Table Γ (fun i => (points (x i)).toPerm (g i)) := by
  let n := fun i => degree (x i)
  have hi : Scan.Table Γ (fun i => (x i).base.action ((g i)⁻¹)) := by
    apply Word.congr (hg.inv h.size)
    intro i
    simp only [map_inv]
  exact Scan.table h.count ((h.liftFin n).value
    (fun j => (g j.1)⁻¹) (hi.liftFin n) Sigma.snd (Num.finIndex Γ n))

end GI.RAM.QuarticProjection.Inflation.Chief.View
