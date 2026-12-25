module

public import GIReduce.Bound.Height.Supported.Factors

@[expose] public section

/-!
# Exact ordinary frame for an S3 restoration

The cover has the original top degree and one copy of the marked
letter action. The only extra slot contains the top points and has
trivial image. The denominator is the product of individual selected
blocks on the independent cover.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Late

open GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {Φ : ℝ} (L : x.Late Φ)

theorem factor_conjugate (g : x.Carrier) (u v : x.readTop.ker)
    (hv : v.val = g*u.val*g⁻¹) (a : x.Slots) :
    L.factor (x.slotAction (x.readTop g) a) v =
      L.numberedCover.project g * L.factor a u * (L.numberedCover.project g)⁻¹ := by
  cases a with
  | inr i =>
    change L.factor (.inr i) v = _
    rw [L.factor_dummy,L.factor_dummy,mul_one,mul_inv_cancel]
  | inl i =>
    have he : x.unpack v = MulAut.conjNormal (x.enlargement.equiv.symm g) (x.unpack u) := by
      apply Subtype.ext
      change x.enlargement.equiv.symm v.val = _
      rw [hv,map_mul,map_mul,map_inv,MulAut.conjNormal_apply]
      rfl
    change L.factor (.inl (x.rowAction (x.readTop g) i)) v = _
    apply L.view_injective
    rw [L.factor_slot,map_mul,map_mul,map_inv,L.view_project,L.factor_slot,he]
    exact L.schedule.slot_conjugate (x.enlargement.equiv.symm g) (x.unpack u) i.val

variable (z : GeneratorCoset x.P.hull)

def frame : Frame (L.request z) where
  kernel := x.readTop.ker
  normal := x.readTop.normal_ker
  full := L.full_kernel
  generators := x.kernelGens
  generated := x.kernel_generated
  short := x.kernel_short.trans (Nat.pow_le_pow_left (L.request z).degree_le_measure 2)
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
  factor a := L.factor (x.numbering.symm a)
  lift a := x.lifted (x.numbering.symm a)
  value _ _ := rfl
  same a := L.factor_same (x.numbering.symm a)
  different _ _ h := L.factor_other _ _ (x.numbering.symm.injective.ne h)
  separate g := by
    refine Iff.trans ?_ (L.factor_separate g)
    refine ⟨fun h i => ?_,fun h a => h (x.numbering.symm a)⟩
    obtain ⟨a,rfl⟩ := x.numbering.symm.surjective i
    exact h a
  conjugate g u v hv a := by
    exact (congrArg (fun i => L.factor i v) (x.slots_symm g a)).trans
      (L.factor_conjugate g u v hv _)
  pointwise a g h := L.factor_pointwise _ g (fun y hy =>
    h y (hy.trans (x.numbering.apply_symm_apply a)))

theorem frame_exact : (L.frame z).Exact := x.top_ker

theorem frame_top : (L.frame z).topLog = Nat.clog 2 (Nat.card Q) :=
  congrArg (Nat.clog 2) (Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective x.readTop x.readTop_onto).toEquiv)

theorem frame_cells : (L.frame z).m ≤ n+1 := Nat.succ_le_succ x.active_size

end GI.Faithful.Linked.Presented.Late
