module

public import GIReduce.Bound.LogSquared.TerminalEntry.Install

@[expose] public section

/-!
# A terminal base retains the whole denominator and the cyclic lifts
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
variable {G L H B : Type} [Group G] [Group L] [Group H] [Group B]
    {s k : ℕ} {D : Numbered k s G} {μ : G →* L} (T : Terminal.Hint d D μ)
    (Z : LocalBase d) (i : H →* G) (ρ : H →* Z.group) {ν : H →* B}
    (hk : ν.ker = (μ.comp i).ker ⊓ ρ.ker)

/-- The kernel supplied to the table code can be expressed in the
current subgroup. The charged presentation stays at the original top. -/
def base (hk : ν.ker = (μ.comp i).ker ⊓ ρ.ker) (l : ℕ) : Base d (width d l) ν where
  J := { T.top with classBound := T.top.classBound.increase (width_lower d l) }
  B := { Labels.short Z with classBound := Z.classBound.increase (width_lower d l) }
  top := T.top.classBound
  localBound := Z.classBound
  embed := (D.equiv.toMonoidHom.comp i).prod ρ
  kernel := by
    rw [hk]
    ext g
    rw [Subgroup.mem_inf,MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.mem_ker]
    change μ (i g) = 1 ∧ ρ g = 1 ↔ (T.cover.project (D.equiv (i g)),ρ g) = (1,1)
    rw [T.project_eq,Prod.mk.injEq]
    exact and_congr (map_eq_one_iff _ T.decode.symm.injective).symm Iff.rfl

theorem plain (μ : G →* L) :
    μ.ker = (μ.comp (MonoidHom.id G)).ker ⊓ (1 : G →* (GI.Tables.noExtra d).group).ker := by
  apply le_antisymm (le_inf le_rfl (fun _ _ => rfl)) inf_le_left

theorem product (μ : G →* L) (Z : LocalBase d) :
    (μ.prodMap (MonoidHom.id Z.group)).ker =
      (μ.comp (MonoidHom.fst G Z.group)).ker ⊓ (MonoidHom.snd G Z.group).ker := by
  ext x
  change (μ x.1,x.2) = (1,1) ↔ μ x.1 = 1 ∧ x.2 = 1
  rw [Prod.mk.injEq]

end GI.LogSquared.Wide.TerminalEntry
end
