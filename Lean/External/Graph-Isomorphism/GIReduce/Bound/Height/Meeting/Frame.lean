module

public import GIReduce.Bound.Height.Meeting.Factors

@[expose] public section

/-!
# The exact frame of the common alignment call

At each occupied row the child is the prescribed residual
quotient. A final trivial factor holds the top points. Its top
degree is inherited from the original numbered cover.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} [DecidableEq G] (T : x.Cuts)

theorem factor_conjugate (g : x.Carrier) (u v : x.readTop.ker)
    (hv : v.val = g*u.val*g⁻¹) (a : x.Slots) :
    T.factor (x.slotAction (x.readTop g) a) v =
      T.numberedCover.project g * T.factor a u * (T.numberedCover.project g)⁻¹ := by
  cases a with
  | inr i =>
    change T.factor (.inr i) v = _
    rw [T.factor_dummy,T.factor_dummy,mul_one,mul_inv_cancel]
  | inl i =>
    have he : x.unpack v = MulAut.conjNormal (x.enlargement.equiv.symm g) (x.unpack u) := by
      apply Subtype.ext
      change x.enlargement.equiv.symm v.val = _
      rw [hv,map_mul,map_mul,map_inv,MulAut.conjNormal_apply]
      rfl
    change T.factor (.inl (x.rowAction (x.readTop g) i)) v = _
    apply T.view_injective
    rw [T.factor_slot,map_mul,map_mul,map_inv,T.view_project,T.factor_slot,he]
    exact T.slot_conjugate (x.enlargement.equiv.symm g) (x.unpack u) i.val

variable (A B : GeneratorCoset G)

def frame : Frame (T.request A B) where
  kernel := x.readTop.ker
  normal := x.readTop.normal_ker
  full := T.full_kernel
  generators := x.kernelGens
  generated := x.kernel_generated
  short := x.kernel_short.trans (Nat.pow_le_pow_left (T.request A B).degree_le_measure 2)
  degree := s
  degree_le := Nat.le_add_right _ _
  top := x.topAction
  via := x.top_ker.le
  m := x.active.card+1
  count := Nat.succ_le_succ (x.active_size.trans (Nat.le_add_left _ _))
  owner := x.owner
  slots := x.slots
  equivariant := x.moves
  trivial := x.slots_trivial
  factor a := T.factor (x.numbering.symm a)
  lift a := x.lifted (x.numbering.symm a)
  value _ _ := rfl
  same a := T.factor_same (x.numbering.symm a)
  different _ _ h := T.factor_other _ _ (x.numbering.symm.injective.ne h)
  separate g := by
    refine Iff.trans ?_ (T.factor_separate g)
    refine ⟨fun h i => ?_,fun h a => h (x.numbering.symm a)⟩
    obtain ⟨a,rfl⟩ := x.numbering.symm.surjective i
    exact h a
  conjugate g u v hv a := by
    exact (congrArg (fun i => T.factor i v) (x.slots_symm g a)).trans
      (T.factor_conjugate g u v hv _)
  pointwise a g h := T.factor_pointwise _ g (fun y hy =>
    h y (hy.trans (x.numbering.apply_symm_apply a)))

theorem frame_exact : (T.frame A B).Exact := x.top_ker

theorem frame_top : (T.frame A B).topLog = Nat.clog 2 (Nat.card Q) :=
  congrArg (Nat.clog 2) (Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective x.readTop x.readTop_onto).toEquiv)

theorem frame_cells : (T.frame A B).m ≤ n+1 := Nat.succ_le_succ x.active_size

end GI.Faithful.Linked.Presented.Cuts
