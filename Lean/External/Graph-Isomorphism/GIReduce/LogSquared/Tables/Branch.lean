module

public import GIReduce.LogSquared.Tables.Plan

@[expose] public section

/-!
# One coset of the transitive subgroup

Return to the original group before shifting back. Each restricted
cell is computed once. The inner tree consumes the resulting matrix.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)

variable {E : ℕ} {a : Fin m}
variable (P : Plan μ ρ σ a B E) (c : Cells G n) (u : G) (f : Reply I)

def restore (z : Answer (σ.stabilizer a)) : Answer G :=
  shift u ((Scope.stabilizer R σ a).send z)

def branch : Solver I (Answer G) :=
  (matrix (slice R hg rels hr ρ σ a c u)).bind fun y =>
    (inner R hg rels hr P y).bind fun z => .done (restore R u z)

theorem branch_budget (hb : 1 ≤ B) :
    Budget B s (n^2 + E^3) f (branch R hg rels hr P c u) := by
  unfold branch
  apply budget_bind
  · exact matrix_budget _ _ (slice_budget R hg rels hr ρ σ a c u f · · hb)
  rw [Budget,Query.requests_bind,Query.requests,List.append_nil]
  exact inner_budget R hg rels hr P _ f

theorem branch_size : Compact s ((branch R hg rels hr P c u).run f) := by
  rw [branch,Query.run_bind,Query.run_bind,Query.run,restore]
  exact shift_compact _ ((Scope.stabilizer R σ a).send_compact
    (inner_size R hg rels hr P _ f
      (matrix_size _ _ (slice_size R hg rels hr ρ σ a c u f))))

theorem branch_exact (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (h : Valid f (branch R hg rels hr P c u)) :
    Exact ((branch R hg rels hr P c u).run f)
      (Matches ρ (entries c) ∩ RightSet (σ.stabilizer a) u) := by
  rw [branch,valid_bind,valid_bind] at h
  let y := (matrix (slice R hg rels hr ρ σ a c u)).run f
  have hy : entries y = alignTable ρ (entries c) (σ.stabilizer a) u :=
    matrix_exact _ f _ (fun i j => slice_exact R hg rels hr ρ σ a c u f P.inside i j hv) h.1
  have hs : SmallCells s y :=
    matrix_size _ f (slice_size R hg rels hr ρ σ a c u f)
  have ht : Row.Rows (μ.comp (σ.stabilizer a).subtype).ker y := by
    rw [Row.Rows,hy]
    intro i j g z hx hz
    change z.val * g.val * u ∈ entries c i (ρ.act j u)
    rw [mul_assoc]
    exact hv _ _ hx hz
  have hu := inner_exact R hg rels hr P y f (hy.symm ▸ rectangle_align ρ (σ.stabilizer a) u hc)
    ht hs h.2.1
  rw [Exact,hy] at hu
  rw [branch,Query.run_bind,Query.run_bind,Query.run,Exact,restore,shift_exact,
    Scope.send_exact,hu,Set.image_image]
  exact matches_align _ _ _ _

end GI.LogSquared.Star
