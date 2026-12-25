module

public import GIReduce.Bound.Height.Rows.Upper

@[expose] public section

/-!
# The two residual levels needed by a row

A single local map out of the aligned kernel suffices. For the
quotient by the inner row only the terminal residual matters. Each
paid test uses only the residual at the parent height minus the
simple price. Neither argument assumes the general subgroup theorem.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height Subgroup Function

variable {d : ℕ} {j : Internal d} {F : Frame j}
    (x : F.RowSource) (b : Bool) (r : x.Row b) (h : x.Contains b)

def Preserves (k : ℕ) : Prop :=
  residual k x.S ≤ (residual k (x.Parent b r)).comap (x.parent b r)

theorem preserves_of_onto (ho : Surjective (x.parent b r)) (k : ℕ) :
    x.Preserves b r k := residual.forward _ ho k

theorem upper_at (hp : x.Preserves b r (height (x.Parent b r) - 1)) :
    At (height (x.Parent b r) - 1) ((x.P b r) ⧸ x.core b r h) := by
  let q := (QuotientGroup.mk' (x.core b r h)).comp (x.rowMap b r)
  have hq : Surjective q := (QuotientGroup.mk'_surjective _).comp (x.rowMap_onto b r)
  apply residual.bot.mp
  rw [← residual.map q hq,Subgroup.map_eq_bot_iff]
  exact fun g hg => (QuotientGroup.eq_one_iff _).mpr (x.inner_of_terminal b r h g (hp hg))

variable (a : x.Orbit b r)

noncomputable def sourceRead : F.Residual a.val.val.1 →* x.T b r :=
  (x.align b r a).toMonoidHom.comp (F.terminalRead a.val.val)

theorem sourceRead_onto : Surjective (x.sourceRead b r a) :=
  (x.align b r a).surjective.comp (F.terminalRead_onto a.val.val)

theorem sourceRead_apply (w : F.partPre (some b)) :
    x.sourceRead b r a (F.cell a.val.val.1 w.val) = x.read b r a w := by
  rw [sourceRead,MonoidHom.comp_apply,F.terminalRead_apply]
  rfl

theorem sourceRead_move (w : F.partPre (some b)) (g : x.S) :
    x.sourceRead b r a (MulAut.conjNormal (x.location a.val.val.1 g)
      (F.cell a.val.val.1 w.val)) = x.read b r a (x.conjugate b g w) := by
  rw [sourceRead,MonoidHom.comp_apply,location,MonoidHom.comp_apply,F.terminalRead_move]
  rfl

theorem source_paid :
    Paid (height (x.Parent b r)) (x.sourceRead b r a) := by
  have := F.parent_nontrivial a.val.val
  have ht := (residual.last (F.Part a.val.val.1)).2.2.1.2.2 _ _ (x.sourceRead_onto b r a)
  have he : height (F.Part a.val.val.1) - 1 + 1 = height (x.Parent b r) := by
    rw [x.slot_eq b r _ a.property]
    exact Nat.sub_add_cancel (x.parent_height b r)
  exact he ▸ ht

theorem controls (g : x.S) (hc : Controls (x.sourceRead b r a) (x.location a.val.val.1 g)) :
    Controls (x.coordinate b r h a) (x.rowMap b r g) := by
  constructor
  · intro y hy
    obtain ⟨w,rfl⟩ := x.innerMap_onto b r h y
    rw [← x.innerMap_conjugate,x.coordinate_apply,← x.sourceRead_move]
    apply hc.kernel
    rw [x.sourceRead_apply,← x.coordinate_apply b r h]
    exact hy
  intro hi
  obtain ⟨t,ht⟩ := hc.inner hi
  refine ⟨t,fun y => ?_⟩
  obtain ⟨w,rfl⟩ := x.innerMap_onto b r h y
  rw [← x.innerMap_conjugate,x.coordinate_apply,x.coordinate_apply,
    ← x.sourceRead_move,ht,x.sourceRead_apply]

theorem paid (hp : x.Preserves b r (height (x.Parent b r) - price (x.T b r))) :
    Paid (height (x.Parent b r)) (x.coordinate b r h a) := by
  obtain ⟨ht,hc⟩ := paid_iff.mp (x.source_paid b r a)
  apply paid_iff.mpr
  refine ⟨ht,?_⟩
  rw [← residual.map _ (x.rowMap_onto b r)]
  rintro _ ⟨g,hg,rfl⟩
  apply x.controls b r h a g
  apply hc
  rw [x.slot_eq b r _ a.property]
  exact hp hg

end GI.Faithful.Ordinary.Frame.RowSource
