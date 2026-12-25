module

public import GIReduce.Bound.Height.Refine.Ready
public import GIReduce.Bound.Height.AlignedTables.Quartic.Classes.Detected

@[expose] public section

/-!
# An independent action after translation to common coordinates

For a side contained in a common comparison we can read the side's
stabilizer names on the computed subgroup. Its row patches are still
independent. Only the projected names are compared with the linked
classes of the original side.
-/

namespace GI.Faithful.Linked.Presented.Common.Inside

variable {G Q : Type} [Group G] [Group Q] [Finite G] [DecidableEq G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A : x.Side} {C : x.Common}
    (h : C.Inside A) (T : A.presented.Cuts)

noncomputable def restricted : Panel (T.window.pull C.Top.subtype) C.group :=
  T.panel.pull C.Top.subtype h.inclusion C.projection.top C.projection.onto (fun _ => rfl)

theorem fixes (i : Fin k) (g : C.group) (hg : ∀ p, x.P.owner p = i → C.projection.points g p = p) :
    (h.restricted T).Silent i g := by
  intro p hp
  change T.action (h.inclusion g) p = p
  by_cases ha : T.window.active p
  · have hn := (T.active_iff p).mp ha
    have he := T.action_name (h.inclusion g) p
    rw [hn] at he
    exact he.trans ((congrArg T.names.name (hg p hp)).trans hn)
  exact T.unused _ _ ha

theorem restricted_complete (hc : C.Independent) : (h.restricted T).Complete := by
  intro i g hg
  let v : C.projection.top.ker := ⟨g,hg⟩
  let w := x.P.patch i (C.kernel v)
  let y : C.group := ⟨w.val,hc v i⟩
  have hy : C.projection.top y = 1 := Subtype.ext w.property
  refine ⟨y,hy,h.fixes T i (g*y⁻¹) ?_,?_⟩
  · intro p hp
    have hq : x.P.owner ((C.projection.points y)⁻¹ p) = i := by
      have hv := C.projection.moves y⁻¹ p
      rw [map_inv,map_inv,hy,inv_one,map_one] at hv
      exact hv.trans hp
    rw [map_mul,map_inv,Equiv.Perm.mul_apply]
    exact (x.P.patch_inside i (C.kernel v) hq).symm.trans
      ((C.projection.points y).apply_symm_apply p)
  intro t ht
  apply h.fixes T t
  intro p hp
  apply x.P.patch_outside i (C.kernel v)
  intro he
  exact ht (hp.symm.trans he ▸ fun _ _ => Iff.rfl)

end GI.Faithful.Linked.Presented.Common.Inside
