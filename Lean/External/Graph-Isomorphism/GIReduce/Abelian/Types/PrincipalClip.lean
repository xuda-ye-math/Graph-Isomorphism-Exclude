module

public import GIReduce.Abelian.Types.Clip
public import GIReduce.Abelian.Types.Chart
public import GITheory.Abelian.Types.RowsProduct

@[expose] public section

/-!
# Masking in principal and general row charts

Both constructions work on the supplied numbered chart. They do not
require an action of the denoted group on those numbered points.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

open GI.Abelian.Preliminary

variable [Finite V] [DecidableEq (Index ρ H)] (C : p.Chart ρ)
    (rows : List (Index ρ H)) (s : List H)

def clip := Masking.restrict (p.separately ρ) C.map rows s

theorem clips [Fintype (Index ρ H)] (hr : ∀ a, a ∈ rows) (hs : listGroup s = ⊤) :
    Clips (chartDenote (p.denote ρ) C.map C.kernel) (p.top ρ) (p.kernelProduct ρ)
      (p.clip ρ C rows s) := by
  refine Masking.clips _ _ _ _ hr hs _ C.kernel _ _ ?_ (p.assemble ρ) ?_
    (fun a => (component a).left.rangeRestrict) ?_
  · rw [p.separately_range]
    exact congrArg MonoidHom.ker (MonoidHom.ext fun w => (p.denote_top ρ w).symm)
  · exact fun f => (p.denote_separately ρ f).symm
  · exact p.family_coordinate ρ

namespace Rows.Factors

variable {p} {I : Type*} {S : p.Rows I} {K : I → Type*} [∀ i, Group (K i)]
    (D : S.Factors K) [DecidableEq I] {n : ℕ} (φ : S.group →* Equiv.Perm (Fin n))
    (labels : List I)

theorem clips (hφ : φ.ker ≤ D.denote.ker) (hr : ∀ i, i ∈ labels) (hs : listGroup s = ⊤) :
    Clips (chartDenote D.denote φ hφ) D.top D.product
      (Masking.restrict S.separately φ labels s) := by
  refine Masking.clips _ _ _ _ hr hs _ hφ _ _ ?_ D.insert (fun _ => rfl)
    D.project D.product_insert
  rw [S.separately_range]
  exact congrArg MonoidHom.ker (MonoidHom.ext fun z => (D.top_denote z).symm)

end Rows.Factors

end GI.Abelian.Types.Projection
