module

public import GIReduce.Bound.LogSquared.VisibleTable.Nested

@[expose] public section

/-!
# The denominator fixes even the surviving factor indices
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open Factors GI.Tables.Fixed.Joint
variable (y : Job s H) (hi : μ.ker ≤ D.embed.range)
    (hb : (μ.comp D.embed).ker ≤ y.B)

include hb in
theorem indices :
    (μ.comp ((Builder.aligned y).nested D).embed).ker ≤
      (Factors.action (Builder.aligned y).action
        (family (Joint.Section.ofJob D y).seed)).toPerm.ker := by
  let x := Joint.Section.ofJob D y
  let z := x.seed
  intro g hg
  have hu : g.val ∈ x.U := y.factor.chief.strict.le (hb hg)
  have he : up x ⟨g.val,hu⟩ = g := Subtype.ext rfl
  apply ((Factors.action x.action (family z)).ker_iff_fixed g).mpr
  intro i
  apply Factors.injective x.action (family z)
  exact (Factors.equivariant x.action (family z) i g).trans
    ((congrArg ((slots z).act (name x.action (family z) i)) he.symm).trans
      (fixed_slots z _ _))

end GI.LogSquared.Wide.VisibleTable
end
