module

public import GIReduce.Vector.Affine.Principal.LayerSearch
public import GITheory.Vector.Affine.Principal.ProjectiveAction

@[expose] public section

/-!
# One permutation quotient and the next normal subgroup

A quotient presentation records the exact kernel on the active algebra.
Its intersection with the current normal subgroup is found by fixing a
permutation domain, using the faithful cover to sift the remaining action.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

open Equiv

structure LayerMap (N : Frame.{0,0} p P d) (J : Subgroup N.G) [J.Normal] where
  size : ℕ
  map : N.G →* Perm (Fin size)
  exact : map.ker = (N.action.layerAction J).ker

namespace LayerMap

variable {J : Subgroup N.G} [J.Normal] (q : N.LayerMap J) (K : N.NormalNode)

def next [DecidableEq P] : N.NormalNode where
  group := K.group ⊓ q.map.ker
  normal := inferInstance
  gens := N.domain.reduce
    (N.π.kernelList (RightAction.ofPerm q.map) N.points (List.finRange _) K.gens)
  generated := by
    rw [N.domain.reduce_eq,N.π.kernelList_correct _ _ _ _ List.mem_finRange
      (N.π.sum_base_of_faithful _ _ _ N.full N.faithful _),K.generated,RightAction.toPerm_ofPerm]
  short := N.domain.reduce_bound _

theorem next_eq [DecidableEq P] :
    (q.next K).group = K.group ⊓ (N.action.layerAction J).ker :=
  congrArg (K.group ⊓ ·) q.exact

theorem centralizes [DecidableEq P] (g : N.G) (hg : g ∈ (q.next K).group) :
    ∀ k ∈ J, N.action.act g * N.action.act k = N.action.act k * N.action.act g :=
  (N.action.layerAction_ker J _).mp ((q.next_eq K).le hg).2

theorem strict [DecidableEq P] (h : J ≤ K.group) (he : N.action.layerCenter J =
    N.action.intertwiners ⊤) (ha : ¬ J ≤ N.Scalars) : (q.next K).group < K.group := by
  refine lt_of_le_not_ge inf_le_left (fun hk => ha ?_)
  intro g hg
  apply (N.scalar_iff _).mpr
  rw [← he]
  refine (N.action.layer_center_iff _ _).mpr ⟨N.action.layer_mem hg,?_⟩
  exact N.action.centralizes_layer _ _
    (fun T ht => ((N.action.intertwines_iff _ _).mp ht g (Subgroup.mem_top _)).symm)
    (fun k hk' => (q.centralizes K g (hk (h hg)) k hk').symm)

theorem index : q.map.ker.index = Nat.card (N.action.layerAction J).range := by
  rw [q.exact,Subgroup.index_ker]

end LayerMap
end GI.Vector.Affine.Frame
