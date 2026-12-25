module

public import GIReduce.Bound.Height.Rows.Display

@[expose] public section

/-!
# The original slot and the positions of each orbit

Every orbit lies over one original local group because the entire
aligned kernel is trivial on slots. In particular an orbit cannot
exceed the log order of that single group.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open Function

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource) (b : Bool) (r : x.Row b)

abbrev Orbit := {a : F.Active b // x.rowOf b a = r}

noncomputable def first : x.Orbit b r := ⟨x.origin b r,x.row_origin b r⟩

instance orbit_nonempty : Nonempty (x.Orbit b r) := ⟨x.first b r⟩

noncomputable def slot := (x.origin b r).val.1

theorem slot_eq (a : F.Active b) (h : x.rowOf b a = r) : a.val.1 = x.slot b r := by
  obtain ⟨g,hg⟩ := (x.same_row b a (x.origin b r)).mp (h.trans (x.row_origin b r).symm)
  have he : F.slots g.val.val = 1 := F.trivial ((x.kernel_iff _).mp g.property)
  have ht : F.slots g.val.val a.val.1 = x.slot b r :=
    congrArg (fun t : F.Active b => t.val.1) hg
  rw [he,Equiv.Perm.one_apply] at ht
  exact ht

theorem slot_act (g : x.D) :
    x.slot b ((x.layer b).action.act r g) = F.slots g.val⁻¹ (x.slot b r) :=
  (x.slot_eq b _ (F.activeSlots b g.val⁻¹ (x.origin b r))
    (by rw [x.row_act,x.row_origin])).symm

noncomputable def index (a : x.Orbit b r) : (F.factors (x.slot b r)).Index :=
  (Equiv.sigmaSubtype (β := fun i => (F.factors i).Index) (x.slot b r))
    ⟨a.val.val,x.slot_eq b r a.val a.property⟩

theorem index_eq (a : x.Orbit b r) : Sigma.mk (x.slot b r) (x.index b r a) = a.val.val := by
  let e := Equiv.sigmaSubtype (β := fun i => (F.factors i).Index) (x.slot b r)
  exact congrArg Subtype.val (e.symm_apply_apply ⟨a.val.val,x.slot_eq b r _ a.property⟩)

theorem index_injective : Injective (x.index b r) := by
  intro a c h
  exact Subtype.ext (Subtype.ext ((x.index_eq b r a).symm.trans
    ((congrArg (Sigma.mk (x.slot b r)) h).trans (x.index_eq b r c))))

theorem orbit_size : Nat.card (x.Orbit b r) ≤ (F.factors (x.slot b r)).maps.length :=
  (Nat.card_le_card_of_injective _ (x.index_injective b r)).trans_eq (Nat.card_fin _)

theorem orbit_log : Nat.card (x.Orbit b r) ≤ Nat.log 2 (Nat.card (F.Part (x.slot b r))) :=
  (x.orbit_size b r).trans (F.factors_bound _)

theorem orbit_max : Nat.card (x.Orbit b r) ≤ F.maxLog :=
  (x.orbit_log b r).trans ((Nat.log_le_clog _ _).trans (F.local_le _))

def rankedFiber {A B R : Type} (C : A → Type) (e : Sigma C ≃ B)
    (l : A → R) (m : B → R) (h : ∀ p, m (e p) = l p.1) (t : R) :
    {i // m i = t} ≃ Σ a : {a // l a = t}, C a.val :=
  (Equiv.subtypeEquiv e (p := fun p => l p.1 = t)
    (q := fun i => m i = t) (fun p => by rw [h])).symm.trans
      (Equiv.subtypeSigmaEquiv C (fun a => l a = t))

noncomputable def fiberEquiv : (x.display b).Fiber r ≃
    Σ a : x.Orbit b r, (F.alphabet a.val.val).Index :=
  rankedFiber (fun a : F.Active b => (F.alphabet a.val).Index) (F.markNumber b)
    (x.rowOf b) (x.owner b) (x.owner_number b) r

theorem fiber_size : Nat.card ((x.display b).Fiber r) =
    ∑ a : x.Orbit b r, (F.alphabet a.val.val).points.length := by
  rw [Nat.card_congr (x.fiberEquiv b r),Nat.card_sigma]
  exact Finset.sum_congr rfl (fun _ _ => Nat.card_fin _)

end GI.Faithful.Ordinary.Frame.RowSource
