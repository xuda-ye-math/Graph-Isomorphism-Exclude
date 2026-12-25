module

public import GIReduce.Vector.Affine.Principal.PerfectDegree

@[expose] public section

/-!
# Selected perfect slots of an affine frame

A slot retains its actual lift to the acting group, its simple quotient
and its central simple algebra. Families are indexed by finite types so
that collecting another layer only takes a disjoint union of indices.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

structure SelectedSlot (N : Frame.{0,0} p P d) where
  U : Subgroup N.G
  T : Type
  [group : Group T]
  [finite : Finite T]
  [simple : IsSimpleGroup T]
  [perfect : Group.IsPerfect T]
  π : U →* T
  onto : Function.Surjective π
  kernel : ∀ g : U, π g = 1 ↔ g.val ∈ N.Scalars
  algebra : IsSimpleRing (N.action.layerAlgebra U)
  center : N.action.layerCenter U = N.action.intertwiners ⊤
  active : 2 ≤ N.action.slotDegree U

attribute [instance] SelectedSlot.group SelectedSlot.finite SelectedSlot.simple SelectedSlot.perfect

theorem SelectedSlot.agree (s : SelectedSlot N) (x y : s.U)
    (h : N.action.left x.val = N.action.left y.val) : s.π x = s.π y := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul,s.kernel]
  apply (N.action.central_iff _).mpr
  rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,h,inv_mul_cancel]
  exact fun _ => by rw [one_mul,mul_one]

structure SlotFamily (N : Frame.{0,0} p P d) where
  I : Type
  [finite : Fintype I]
  slot : I → SelectedSlot N

attribute [instance] SlotFamily.finite

namespace SlotFamily

variable (A B : SlotFamily N)

abbrev U (i : A.I) := (A.slot i).U
abbrev T (i : A.I) := (A.slot i).T

def Commutes : Prop :=
  ∀ i j, i ≠ j → ∀ g ∈ A.U i, ∀ k ∈ A.U j,
    N.action.act g * N.action.act k = N.action.act k * N.action.act g

def empty (N : Frame.{0,0} p P d) : SlotFamily N where
  I := Empty
  slot := Empty.elim

def append : SlotFamily N where
  I := A.I ⊕ B.I
  slot := Sum.elim A.slot B.slot

theorem card_append :
    Fintype.card (A.append B).I = Fintype.card A.I + Fintype.card B.I :=
  Fintype.card_sum

theorem append_commutes (ha : A.Commutes) (hb : B.Commutes)
    (hc : ∀ i j, ∀ g ∈ A.U i, ∀ k ∈ B.U j,
      N.action.act g * N.action.act k = N.action.act k * N.action.act g) :
    (A.append B).Commutes := by
  rintro (i|i) (j|j) h g hg k hk
  · exact ha i j (mt (congrArg Sum.inl) h) _ hg _ hk
  · exact hc i j g hg k hk
  · exact (hc j i k hk g hg).symm
  · exact hb i j (mt (congrArg Sum.inr) h) _ hg _ hk

theorem left_commutes (h : A.Commutes) :
    ∀ i j, i ≠ j → ∀ g ∈ A.U i, ∀ k ∈ A.U j,
      N.action.left g * N.action.left k = N.action.left k * N.action.left g := by
  intro i j hij g hg k hk
  exact LinearEquiv.ext fun v => LinearMap.congr_fun
    (h i j hij g⁻¹ ((A.U i).inv_mem hg) k⁻¹ ((A.U j).inv_mem hk)) v

end SlotFamily

namespace PerfectLayer

variable {K : N.NormalNode} (u : N.PerfectLayer K) [Nontrivial N.V]
    (he : IsField (N.action.intertwiners ⊤)) (hs : N.action.Simple)

noncomputable def selectedSlot (i : u.Index) : SelectedSlot N where
  U := u.lift i
  T := u.w.factor i
  π := (u.imageEquiv i).symm.toMonoidHom.comp (u.quotient.subgroupMap (u.lift i))
  onto := (u.imageEquiv i).symm.surjective.comp (u.quotient.subgroupMap_surjective _)
  kernel := by
    intro g
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff,Subtype.ext_iff]
    exact u.quotient_iff _ (u.w.upper_le i g.property)
  algebra := u.lift_simple he hs i
  center := u.lift_center he i
  active := u.degree_two he i

noncomputable def family [DecidableEq P] : SlotFamily N where
  I := u.Index
  slot := u.selectedSlot he hs

theorem family_commutes [DecidableEq P] : (u.family he hs).Commutes :=
  u.lifts_commute

end PerfectLayer
end GI.Vector.Affine.Frame
