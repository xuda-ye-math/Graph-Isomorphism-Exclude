module

public import GIReduce.LogSquared.Tables.Labels

@[expose] public section

/-!
# Installing a refinement in an overgroup

Only the original row image and a designated transitive subgroup are
used to construct the outer labels. The section kernel acts trivially
on both the outer labels and the internal row image.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable (ρ : RightAction G (Fin n)) (N : Node ρ.toPerm.range)
variable {E : ℕ} (hf : μ.ker ≤ ρ.toPerm.ker)
    (i : Fin n) (ht : (onRows ρ N).Transitive)
    (C : Refinement (onRows ρ N) i B E)

def plan : Plan μ ρ (labels R ρ N) (origin R ρ N) B E where
  T := N.group
  group := inferInstance
  listing := partList R ρ N
  image := restricted R ρ N
  row := onRows ρ N
  point := i
  transitive := ht
  action := row_action R ρ N
  inside := by
    intro g h
    apply (stabilizes R ρ N g).mpr
    have he : ρ.toPerm.rangeRestrict g = 1 := Subtype.ext (MonoidHom.mem_ker.mp (hf h))
    rw [he]
    exact N.group.one_mem
  fixed := by
    intro g h
    exact MonoidHom.mem_ker.mpr (Subtype.ext (Subtype.ext (MonoidHom.mem_ker.mp (hf
      (show g.val ∈ μ.ker from h)))))
  tree := C

variable (c : Cells G n) (f : Reply I)

def factor : Solver I (Answer G) := solve R hg rels hr (plan R ρ N hf i ht C) c

theorem factor_exact (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (h : Valid f (factor R hg rels hr ρ N hf i ht C c)) :
    Exact ((factor R hg rels hr ρ N hf i ht C c).run f) (Matches ρ (entries c)) :=
  solve_exact R hg rels hr _ c f hc hv h

theorem factor_trace (hb : 1 ≤ B) :
    Budget B s (N.group.index*(n^2 + E^3)) f (factor R hg rels hr ρ N hf i ht C c) := by
  rw [← N.count (imageList R ρ)]
  exact solve_trace R hg rels hr _ c f hb

end GI.LogSquared.Star
