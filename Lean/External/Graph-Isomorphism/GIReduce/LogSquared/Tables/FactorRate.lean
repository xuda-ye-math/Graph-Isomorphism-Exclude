module

public import GIReduce.LogSquared.Tables.FactorCount
public import GIReduce.Table.Encoding

@[expose] public section

/-!
# One normal simple factor with a bounded refinement

The degree bound concerns the short requests. The number of those
requests depends polynomially on the row count, even if the list
used to construct their labels is longer.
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
variable [N.group.Normal] [IsSimpleGroup N.group] [Group.IsPerfect N.group] (main : CFSG)

variable (c : Cells G n) (f : Reply I)

include main in
theorem one_factor {a b : ℕ} (hb : 1 ≤ B) (hw : B ≤ (d+2)^b) (he : E ≤ (n+2)^a)
    (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c) :
    let x := factor R hg rels hr ρ N hf i ht C c
    Budget ((d+2)^b) s ((n+2)^(CFSG.Scale.outerPower+1+(max 2 (a*3)+1))) f x ∧
      Compact s (x.run f) ∧ (Valid f x → Exact (x.run f) (Matches ρ (entries c))) := by
  have h := factor_trace R hg rels hr ρ N hf i ht C c f hb
  refine ⟨⟨h.1.trans ?_,?_⟩,solve_size R hg rels hr (plan R ρ N hf i ht C) c f,
    factor_exact R hg rels hr ρ N hf i ht C c f hc hv⟩
  · apply Tables.Size.mul ((labels_bound ρ N i ht main).trans
      (Nat.pow_le_pow_left (Nat.le_add_right n 2) _))
    exact Tables.Size.plus (by omega) (Nat.pow_le_pow_left (Nat.le_add_right n 2) 2)
      ((Nat.pow_le_pow_left he 3).trans_eq (pow_mul _ _ _).symm)
  intro j hj
  exact I.mono hw (h.2 j hj)

end GI.LogSquared.Star
