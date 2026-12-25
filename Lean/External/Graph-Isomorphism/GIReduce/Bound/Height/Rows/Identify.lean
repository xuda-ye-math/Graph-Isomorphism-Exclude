module

public import GIReduce.Bound.Height.Rows.Local

@[expose] public section

/-!
# Computing an identification of the simple groups in one row

Traverse the orbit of its first numbered position using the actual
generators of the aligned top kernel. Each successful representative
transports one simple coordinate to that of the first position.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Sift

variable {d : ℕ} {j : Internal d} {F : Frame j}

noncomputable def identify {a c : F.Axis} (he : a = c) : F.Atom a ≃* F.Atom c := by
  subst c
  exact MulEquiv.refl _

namespace RowSource

variable (x : F.RowSource) (b : Bool) (r : x.Row b)

abbrev T := F.Atom (x.origin b r).val

noncomputable def moveList := orbitReps (x.positions b) (F.positionNumber b (x.origin b r)) x.kernelList

theorem moveList_size : (x.moveList b r).length ≤ F.positionCount b := by
  simpa only [moveList,Fintype.card_fin] using
    orbitReps_length (x.positions b) (F.positionNumber b (x.origin b r)) x.kernelList

theorem moveList_complete (a : x.Orbit b r) :
    ∃ g ∈ x.moveList b r, F.activeSlots b g.val a.val = x.origin b r := by
  have he : (x.layer b).layer.parent (F.positionNumber b (x.origin b r)) =
      (x.layer b).layer.parent (F.positionNumber b a.val) :=
    (x.row_origin b r).trans a.property.symm
  obtain ⟨g,hg,ht⟩ := ((x.layer b).same _ _).mp he
  obtain ⟨y,hy,hw⟩ := orbitReps_complete (x.positions b) (F.positionNumber b (x.origin b r))
    x.kernelList (x.kernel_eq.ge hg)
  have hv := hw.trans ht
  rw [x.positions_act] at hv
  have hk := (F.positionNumber b).injective hv
  rw [map_inv] at hk
  exact ⟨y,hy,(congrArg (F.activeSlots b y.val) hk.symm).trans
    ((F.activeSlots b y.val).apply_symm_apply _)⟩

noncomputable def moveToFirst (a : x.Orbit b r) : {g : x.S // F.activeSlots b g.val.val a.val = x.origin b r} :=
  let t := Service.pick (x.moveList b r) _ (x.moveList_complete b r a)
  ⟨⟨t.val,x.kernel_eq.le (orbitReps_inside _ _ _ _ t.property.1)⟩,t.property.2⟩

noncomputable def align (a : x.Orbit b r) : F.Atom a.val.val ≃* x.T b r :=
  let g := x.moveToFirst b r a
  (F.axisIso g.val.val.val a.val.val).trans (identify (congrArg Subtype.val g.property))

noncomputable def read (a : x.Orbit b r) : F.partPre (some b) →* x.T b r :=
  (x.align b r a).toMonoidHom.comp (F.activeMap b a.val)

theorem read_one (a : x.Orbit b r) (w : F.partPre (some b)) :
    x.read b r a w = 1 ↔ F.activeMap b a.val w = 1 :=
  map_eq_one_iff _ (x.align b r a).injective

theorem read_onto (a : x.Orbit b r) : Function.Surjective (x.read b r a) :=
  (x.align b r a).surjective.comp (F.active_onto b a.val)

theorem read_distinct : Function.Injective (fun a => (x.read b r a).ker) := by
  intro a c he
  apply Subtype.ext
  apply F.active_distinct b
  ext w
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← x.read_one b r a,← x.read_one b r c]
  exact SetLike.ext_iff.mp he w

end RowSource
end GI.Faithful.Ordinary.Frame
