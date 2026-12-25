module

public import GIReduce.Bound.Height.Joined.Quartic.Panel
public import GIReduce.Bound.Height.AlignedTables.Quartic.Classes.Expansion

@[expose] public section

/-!
# Testing a translated side against the original selected classes

The current top need only be a subgroup of the original top. Lift
the top of the right multiplier before restricting the second panel.
This leaves a comparison over the smaller top, with the full shift
retained separately for the two actions.
-/

namespace GI.Faithful.Linked.Presented.Common.Inside

open GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] [DecidableEq G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A : x.Side} {C : x.Common}
    (h : C.Inside A) {Φ : ℝ} {S : Schedule A.projection Φ}
    (D : Classes (x := A.presented) S) (z : A.projection.hull)

noncomputable def classShift : D.joined.P.hull :=
  (D.joined.enlargement.lifting x.numbered D.panel.top).pick (A.projection.read z)

theorem classShift_top : D.panel.top (classShift D z) = A.projection.read z :=
  D.joined.enlargement.lifted x.numbered D.panel.top D.panel.onto _

noncomputable abbrev filterLeft := h.restricted D.cuts
noncomputable abbrev filterRight := D.panel.preimage C.Top

noncomputable def pairedFilter :=
  (h.filterLeft D).paired (filterRight (C := C) D)
    C.host (D.preimage_numbered C.Top C.numbered) C.numbered

noncomputable abbrev filtered := (h.filterLeft D).Joined (filterRight (C := C) D)
  (D.cuts.panel.action z) (D.panel.action (classShift D z))

theorem filter_exact :
    (h.filterLeft D).left (filterRight (C := C) D) '' h.filtered D z = h.shifted S z := by
  ext g
  change _ ↔ h.inclusion g * z ∈ S.expanded
  erw [D.expanded_iff,map_mul,map_mul]
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨p.val.2.val * classShift D z,?_,?_⟩
    · rw [map_mul,classShift_top]
      exact congrArg (fun q : C.Top => q.val * A.projection.read z) p.property.symm
    rw [map_mul]
    exact hp.symm
  rintro ⟨w,ht,hw⟩
  have he : D.panel.top (w * (classShift D z)⁻¹) = (C.projection.top g).val := by
    erw [map_mul,map_inv,classShift_top,ht,mul_inv_cancel_right]
    rfl
  let y : C.Top.comap D.panel.top :=
    ⟨w * (classShift D z)⁻¹,show D.panel.top (w * (classShift D z)⁻¹) ∈ C.Top by
      rw [he]; exact (C.projection.top g).property⟩
  let p : (h.filterLeft D).Pairs (filterRight (C := C) D) :=
    ⟨(g,y),Subtype.ext he.symm⟩
  refine ⟨p,?_,rfl⟩
  change D.cuts.panel.action (h.inclusion g) * D.cuts.panel.action z =
    D.panel.action (w * (classShift D z)⁻¹) * D.panel.action (classShift D z)
  rw [map_mul,map_inv,inv_mul_cancel_right,hw]

end GI.Faithful.Linked.Presented.Common.Inside
