module

public import GIReduce.LogSquared.Positions.TreeDualPickDiagonal
public import GIReduce.LogSquared.Positions.TreeDualContract

@[expose] public section

/-! # Keeping the kernel and contraction estimate after ordered selection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup Function
open GI.Abelian.Heavy.Normalizer GI.Service
open scoped _root_.Classical
namespace Pick
variable {I H P : Type} [Group H] [Group P] {r p : ℕ}
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) (sectionBits r)) (f : ∀ i, H →* G i)
variable (q : H →* P)
local notation "U" => axisAt s f
local notation "R" => MonoidHom.ker (gate s f)
variable (k : Pick (axisAt s f))

abbrev factor (a : ↥(leaders U)) := T (k.index a).1 (k.index a).2
def projection := (allPassive s f q).rangeRestrict.prod (k.diagonalAt U)

theorem exact_kernel : (k.projection s f q).ker = (jointRead s f q).ker := by
  ext x
  have e : x ∈ (k.projection s f q).ker ↔
      x ∈ (allPassive s f q).rangeRestrict.ker ∧ x ∈ (k.diagonalAt U).ker := Prod.ext_iff
  rw [e]
  rw [k.kernel]
  symm
  exact Prod.ext_iff

variable [Fintype I] [∀ i, Fintype (J i)] [∀ i j, IsSimpleGroup (T i j)]
    [∀ i j, Group.IsPerfect (T i j)] [∀ i j, Finite (T i j)]
    [Finite H] [Fintype ↥(leaders (axisAt s f))]
    (A : Named H I) [∀ i, Finite (A.E i)] {t : ℕ}


omit [∀ i j, Finite (T i j)] [Finite H] in
theorem full (hf : ∀ i, Surjective (f i)) (hp : Small (sectionBits r) P) :
    Surjective (k.projection s f q) := by
  refine jointly (k.diagonalAt U) _ (k.onto U (axis_onto s f hf))
    (passive_small s f q hp) ?_ (allPassive s f q).rangeRestrict_surjective
  exact fun a => (s (k.index a).1).large (k.index a).2

theorem contracted (main : CFSG) (hf : ∀ i, Surjective (f i))
    (hp : Small (sectionBits r) P) (h : Gap A q.ker t) {C : ℕ}
    (w : ↥(leaders U) → ℕ)
    (hw : ∀ a, w a ≤ C * Nat.clog 2 (Nat.card (k.factor s f a))) :
    (4*t+1) * ∑ a, w a ≤ C * Named.orderRate * A.squareCost :=
  contraction A q.ker t R (k.diagonalAt U) (allPassive s f q).rangeRestrict
    (k.onto U (axis_onto s f hf)) (passive_small s f q hp)
    (fun a => (s (k.index a).1).large (k.index a).2)
    (old_passive_le s f q) h main w hw

end Pick

end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
