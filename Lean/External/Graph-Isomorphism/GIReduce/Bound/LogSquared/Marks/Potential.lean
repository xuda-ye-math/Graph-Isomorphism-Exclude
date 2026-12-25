module

public import GIReduce.Bound.LogSquared.Marks.Cut
public import GIReduce.Bound.Height.Rows.Classified
public import GITheory.FPT.Height

@[expose] public section

/-!
# Transferring the height decrement

Equal kernels yield isomorphic row groups, including the images
of each restricted side. Thus the new display needs no further
classification argument to retain the old height budget.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
open Function
variable {F} (x : F.RowSource)

variable (r : x.Row b) (A : (x.presented b).Side)

def ranges {G H K : Type} [Group G] [Group H] [Group K]
    (f : G →* H) (g : G →* K) (h : f.ker = g.ker) : f.range ≃* g.range :=
  (QuotientGroup.quotientKerEquivRange f).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans
      (QuotientGroup.quotientKerEquivRange g))

def localEquiv : (presented b x).Local r ≃* x.P b r :=
  ranges ((projection b x).cut r) ((x.projection b).cut r) (cut_kernel b x r)

theorem side_kernel : ((side b x A).atRow r).ker = (A.atRow r).ker := by
  ext g
  change (side b x A).atRow r g = 1 ↔ A.atRow r g = 1
  constructor
  · intro hg
    apply Subtype.ext
    exact (same_cut b x r (A.includeKernel g)).mp (congrArg Subtype.val hg)
  intro hg
  apply Subtype.ext
  exact (same_cut b x r (A.includeKernel g)).mpr (congrArg Subtype.val hg)

def sideEquiv : (side b x A).row r ≃* A.row r :=
  ranges ((side b x A).atRow r) (A.atRow r) (side_kernel b x r A)

theorem proper (hn : (side b x A).row r ≠ ⊤) : A.row r ≠ ⊤ := by
  intro he
  apply hn
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_congr (sideEquiv b x r A).toEquiv,he,Subgroup.card_top]
  exact (Nat.card_congr (localEquiv b x r).toEquiv).symm

theorem total (main : GI.CFSG) (h : x.Contains b) :
    ∑ r : x.Row b, mass ((presented b x).Local r) ≤ 20480 * ∑ i, mass (F.Part i) := by
  apply le_trans _ (x.classified_total main.factors b h)
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => mass.congr (localEquiv b x i)))

theorem drop (main : GI.CFSG) (h : x.Contains false) (r : x.Row false)
    (A : (x.presented false).Side) (ha : x.Aligned false A)
    (hn : (side false x A).row r ≠ ⊤) (ht : Nontrivial ((side false x A).row r)) :
    potential ((side false x A).row r) + 1/2^15 ≤ F.taskPotential := by
  let e := sideEquiv false x r A
  rw [potential.congr e]
  exact x.first_side_classified main.factors main.outer_estimates r h A ha
    (proper false x r A hn) e.injective.nontrivial

end GI.LogSquared.Marks
end
