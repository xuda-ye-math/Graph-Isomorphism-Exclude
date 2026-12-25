module

public import GIReduce.Bound.LogSquared.VisibleTable.Joint

@[expose] public section

/-!
# The two-column joint image contains the entire old kernel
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
open GI.Tables.Fixed.Joint
variable (y : Job s H) (hi : μ.ker ≤ D.embed.range)
    (hb : (μ.comp D.embed).ker ≤ y.B)
    (z : LettersFactor (Joint.Section.ofJob D y))
    (hk : 5 ≤ k) (hx : 1 < y.degree)

include hi hb in
theorem full :
    let Z := Labels.columns z hk hx
    (μ.prodMap (MonoidHom.id Z.extra.group)).ker ≤
      (Z.scope ((Builder.aligned y).nested D)).embed.range := by
  let x := Joint.Section.ofJob D y
  apply contains ((Builder.aligned y).nested D) x.extension (Labels.columns z hk hx).points
    (inside D _ hi (hb.trans y.kernel))
  intro g hg
  have hm : g.val ∈ x.B := hb hg
  let a : x.D := ⟨g,y.factor.chief.strict.le hm⟩
  refine ⟨Pair.shift x.D x.L a,rfl,MonoidHom.mem_ker.mp (both_fixed z hk hx ?_)⟩
  change (QuotientGroup.mk' x.B g.val,QuotientGroup.mk' x.B 1) = (1,1)
  exact Prod.ext ((QuotientGroup.eq_one_iff _).mpr hm) (map_one _)

end GI.LogSquared.Wide.VisibleTable
end
