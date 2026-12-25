module

public import GIReduce.Bound.Ordinary.Enlarge.Local
public import GIReduce.Bound.Ordinary.Exact.Solver

@[expose] public section

/-!
# The exact ordinary frame of a restoration request

All row maps are transported to the actual numbered cover, so the
request plugs directly into the ordinary solver. The top is the
given group Q. No bound on the number of empty rows is needed.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

open GI.Faithful.Ordinary

theorem factor_conjugate (g : x.Carrier) (u v : x.readTop.ker)
    (hv : v.val = g*u.val*g⁻¹) (a : x.Slots) :
    x.factor (x.slotAction (x.readTop g) a) v =
      x.numberedCover.project g * x.factor a u * (x.numberedCover.project g)⁻¹ := by
  cases a with
  | inr i =>
    change x.factor (.inr i) v = _
    rw [x.factor_dummy,x.factor_dummy,mul_one,mul_inv_cancel]
  | inl i =>
    have he : x.unpack v = MulAut.conjNormal (x.enlargement.equiv.symm g) (x.unpack u) := by
      apply Subtype.ext
      change x.enlargement.equiv.symm v.val = _
      rw [hv,map_mul,map_mul,map_inv,MulAut.conjNormal_apply]
      rfl
    change x.factor (.inl (x.rowAction (x.readTop g) i)) v = _
    apply x.view_injective
    rw [x.factor_slot,map_mul,map_mul,map_inv,x.view_project,x.factor_slot,he]
    exact x.P.slot_conjugate (x.enlargement.equiv.symm g) (x.unpack u) i.val

variable (z : GeneratorCoset x.P.hull)

def frame : Frame (x.request z) where
  kernel := x.readTop.ker
  normal := x.readTop.normal_ker
  full := x.full_kernel
  generators := x.kernelGens
  generated := x.kernel_generated
  short := x.kernel_short.trans (Nat.pow_le_pow_left (x.request z).degree_le_measure 2)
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
  factor a := x.factor (x.numbering.symm a)
  lift a := x.lifted (x.numbering.symm a)
  value _ _ := rfl
  same a := x.factor_same (x.numbering.symm a)
  different _ _ h := x.factor_other _ _ (x.numbering.symm.injective.ne h)
  separate g := by
    refine Iff.trans ?_ (x.factor_separate g)
    refine ⟨fun h i => ?_,fun h a => h (x.numbering.symm a)⟩
    obtain ⟨a,rfl⟩ := x.numbering.symm.surjective i
    exact h a
  conjugate g u v hv a := by
    exact (congrArg (fun i => x.factor i v) (x.slots_symm g a)).trans
      (x.factor_conjugate g u v hv _)
  pointwise a g h := x.factor_pointwise _ g (fun y hy =>
    h y (hy.trans (x.numbering.apply_symm_apply a)))

theorem frame_exact : (x.frame z).Exact := x.top_ker

theorem frame_top : (x.frame z).topLog = Nat.clog 2 (Nat.card Q) :=
  congrArg (Nat.clog 2) (Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective x.readTop x.readTop_onto).toEquiv)

theorem frame_cells : (x.frame z).m ≤ n+1 := Nat.succ_le_succ x.active_size

end GI.Faithful.Linked.Presented
