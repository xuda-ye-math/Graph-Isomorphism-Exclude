module

public import Isomorphism.LogSquared.ProjectionRAM.Test
public import GIReduce.Bound.LogSquared.Chief.Build

@[expose] public section

/-! # The movement of every tag is independent of the initial nonidentity witness -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Simple GI.Tables GI.Tables.Label GI.Tables.Label.Columns
open GI.Tables.Fixed GI.Tables.Fixed.Joint GI.Faithful.Layer
namespace Tags

theorem one_zero {T : Type} [Group T] [DecidableEq T] [Finite T] (l : List T) (m : ℕ)
    (hl : listGroup l = ⊤) (hm : Nat.card T = m) :
    (Numbering.number l m hl hm 1).val = 0 := by
  change (Numbering.elements l m).idxOf 1 = 0
  obtain ⟨r,h⟩ := Sift.stages_head (Numbering.regular T) 1 l m
  rw [Numbering.elements,h]
  simp

theorem same {G T : Type} [Group G] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [DecidableEq T] {m b : ℕ} (δ : G →* MulAut (Fin m → T))
    (y z : T) (hy : y ≠ 1) (hz : z ≠ 1) (e : T ≃ Fin b) :
    Factors.points δ y hy e = Factors.points δ z hz e := by
  apply RightAction.ext
  funext i g
  have a := (Factors.moves δ y hy (column i) g).unique (Factors.moves δ z hz (column i) g)
  change Factors.move δ y e g i = Factors.move δ z e g i
  simp only [Factors.move,Factors.entry,a]

variable {D a : ℕ} {J : TopBase D} {B U : Slice J} (w : PerfectStep B U)
    (v : w.context.Seed)

theorem zero : (v.number 1).val = 0 := by
  let x := w.context
  let : Finite J.cover.group := Finite.of_injective x.base.action x.base.injective
  let : DecidablePred (· ∈ x.B) :=
    fun g => decidable_of_iff (Fibers.member x.base x.factor.lower g = true)
      ((Fibers.member_spec x.base _ _).trans (by rw [x.factor.low]))
  exact one_zero v.generators v.order v.generates v.exact_order.symm

end Tags

end GI.LogSquared.ProjectionRAM
end
