module

public import GIMachine.First.Affine.Chart.Basic
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Restricting coordinate queries to lists and branches
-/

namespace GI.RAM.First.Affine.Chart

open Formula

variable {α β : Type} {Γ : Context α} {z : α → Job}

theorem Input.reindex (h : Input Γ z) (e : β → α) :
    Input (Γ.reindex e) (fun j => z (e j)) :=
  ⟨⟨h.data.toData.reindex e,h.data.degree.reindex e,h.data.measure.reindex e,
      h.data.scale.reindex e⟩,h.lower.reindex e,h.upper.reindex e⟩

theorem Input.liftFin (h : Input Γ z) (n : α → ℕ) :
    Input (Γ.bindFin n) (fun j => z j.1) :=
  ⟨⟨h.data.toData.liftFin n,h.data.degree.liftFin n,h.data.measure.liftFin n,
      h.data.scale.liftFin n⟩,h.lower.liftFin n,h.upper.liftFin n⟩

theorem Seeded.reindex (h : Seeded Γ z) (e : β → α) :
    Seeded (Γ.reindex e) (fun j => z (e j)) :=
  ⟨h.toInput.reindex e,Word.reindex h.marker e,h.root.reindex e⟩

theorem Seeded.liftFin (h : Seeded Γ z) (n : α → ℕ) :
    Seeded (Γ.bindFin n) (fun j => z j.1) :=
  ⟨h.toInput.liftFin n,h.marker.liftFin n,h.root.liftFin n⟩

end GI.RAM.First.Affine.Chart
