module

public import GIReduce.Table.Fixed.Estimates.Radical.Grow
public import GIReduce.Table.Fixed.Estimates.Radical.Locator
public import GITheory.Table.Label.Kernel

@[expose] public section

/-!
# Coordinates of a single nonabelian column

The coordinate interface accepts a row action. For group-only
queries use the canonical one-point action, so no row stabilizer or
table information enters this search. The computed conjugation
action below uses the whole ambient group.
-/

namespace GI.Tables.Fixed.Radical

open GI.ChiefStep GI.Tables.Label GI.Tables.Fixed.Joint

variable {d k a : ℕ} {x : ImageTask d k}

structure Step (B U : Node x) : Prop where
  chief : ChiefStep B.group U.group
  perfect : Group.IsPerfect (sectionGroup B.group U.group)

namespace Step

variable {B U : Node x} (h : Step B U)

include h in
theorem nonabelian : ¬ IsMulCommutative (sectionGroup B.group U.group) := by
  have := B.nontrivial_section _ h.chief.strict
  have := h.perfect
  exact fun he => Group.IsPerfect.not_isSolvable (sectionGroup B.group U.group) inferInstance

def context : Section d x.b x.P where
  base := x.base
  length := x.length
  n := 1
  B := B.group
  U := U.group
  factor := B.factor U h.chief
  nonabelian := h.nonabelian
  source := RightAction.ofPerm 1
  kernel := by
    rw [RightAction.toPerm_ofPerm]
    exact fun _ _ => MonoidHom.mem_ker.mpr rfl
  a := ⟨0,OrbitLayer.count_pos _ (by decide : 1 ≤ 1)⟩

end Step

structure Column (B : Node x) (a : ℕ) where
  upper : Node x
  step : Step B upper
  chart : Coordinates step.context a 0

namespace Column

variable {B U : Node x}

def locate (D : Locator d a 0) (h : Step B U) : Column B a × ℕ :=
  let z := D.locate h.context
  (⟨U,h,z.1⟩,z.2)

variable (c : Column B a)

def count := match c.chart with
  | .numbered z _ => z.count
  | .letters z => z.count

def degree := match c.chart with
  | .numbered z _ => z.count * z.size
  | .letters z => z.count * z.v

theorem positive : 1 ≤ c.count := by
  unfold count
  cases c.chart with
  | numbered z _ => exact z.positive
  | letters z => exact z.positive

theorem size (hd : 5 ≤ d) :
    c.degree ≤ c.count * (Scales.mk d).P ^ Simple.sparseExponent a 0 := by
  unfold degree count
  cases c.chart with
  | numbered z h => exact Nat.mul_le_mul_left _ h
  | letters z =>
    have hu := (z.degree hd).trans ((Nat.le_add_right _ 2).trans (Scales.mk d).degree_le_P)
    exact Nat.mul_le_mul_left _ (hu.trans (Nat.le_self_pow (by unfold Simple.sparseExponent; omega) _))

theorem power :
    ∃ (T : Type) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T) (_ : Group.IsPerfect T),
      Nonempty (sectionGroup B.group c.upper.group ≃* (Fin c.count → T)) := by
  unfold count
  cases c.chart with
  | numbered z _ =>
    exact ⟨z.T,inferInstance,inferInstance,inferInstance,inferInstance,⟨z.coordinates⟩⟩
  | letters z =>
    exact ⟨Decode.Alt z.v,inferInstance,inferInstance,alternatingGroup.isSimpleGroup z.enough,
      GI.Alternating.perfect z.enough,⟨z.coordinates⟩⟩

end Column

end GI.Tables.Fixed.Radical
