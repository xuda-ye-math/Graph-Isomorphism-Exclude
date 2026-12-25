module

public import GITheory.LogSquared.Positions.UpperProduct
public import GITheory.Group.Services.Subnormal

@[expose] public section

/-!
# One position detects an entire minimal normal subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Upper
open RadicalFree Module GI.Abelian.Heavy
variable {I G Q : Type} [Group G] [Group Q] [Fintype I] (A : Named G I)
    [∀ i, Finite (A.E i)] [Finite G] [Finite Q] {q : G →* Q}
    [Group.IsSolvable q.ker] (hq : Surjective q) (hr : RadicalFree Q)
    {k : ℕ} (hk : 0 < k) (hg : A.Gap q k)

include hq hr hk hg

omit [∀ i, Finite (A.E i)] in
theorem detects (M : minima Q) :
    ∃ i, M.val ⊓ (Test.matrix (A.action i)).ker.map q = ⊥ := by
  have := (minimal M).perfect_subnormal (nonabelian_minimum hr (minimal M))
    (show M.val.Normal from inferInstance).isSubnormal le_rfl
  obtain ⟨D⟩ := exists_lift q hq M.val.subtype M.val.subtype_injective
  have hd : D.L.map q = M.val := by
    rw [← subtype_range D.L,← MonoidHom.range_comp,
      show q.comp D.L.subtype = M.val.subtype.comp D.proj from MonoidHom.ext D.agrees,
      MonoidHom.range_comp,MonoidHom.range_eq_top.mpr D.onto,Subgroup.map_top,subtype_range]
  have hpos := hk.trans_le (hg D.L inferInstance (fun h =>
    (minimal M).nontrivial (hd.symm.trans ((Subgroup.map_eq_bot_iff _).mpr h))))
  by_contra! hn
  apply hpos.ne'
  apply Finset.sum_eq_zero
  intro i _
  let R := (Test.matrix (A.action i)).ker
  have := (show R.Normal from inferInstance).map q hq
  have he := ((minimal M).minimal (M.val ⊓ R.map q) inferInstance inf_le_left).resolve_left (hn i)
  have hl : D.L ≤ R := perfect_le_of_image_le
    (f := q) (by rw [hd,← he]; exact inf_le_right)
  change D.L ≤ (Test.matrix (A.action i)).ker at hl
  rw [Test.matrix_ker] at hl
  exact (Movement.trivial_iff _ _).mpr fun x hx => (Test.ker_iff _ x).mp (hl hx)

end Upper

end GI.LogSquared.Positions
end

