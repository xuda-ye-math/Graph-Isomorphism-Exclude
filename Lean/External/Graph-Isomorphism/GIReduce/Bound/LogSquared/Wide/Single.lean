module

public import GIReduce.Bound.LogSquared.Wide.Match

@[expose] public section

/-!
# One-row intersections

The original cells need only be stable under the original kernel.
The local permutation of a single row is necessarily the identity.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
variable {j : Internal d} {F : Frame j} {c : Rules} {w N t : ℕ}
    {C : Base d (width d w) μ}
namespace Room
open GI.Tables GI.Vector.Homogeneous.Terminal
variable (h : Room F c w C N t)
    (R : Numbered k s G) (rels : List G) (hr : listGroup rels = μ.ker)

include h in
theorem one : Room F c w C N 1 :=
  { h with limit := Nat.one_le_pow _ _ (Nat.succ_pos _)
           rows := (by decide : 1+1 ≤ 16).trans h.min }

variable (x y : GeneratorCoset G)

def copy := x.project (Pair.embed G)

theorem full (hx : Stable μ.ker x.solutions) :
    (Wreath.map (Fin 1) μ).ker ≤ listGroup (copy x).generators := by
  rw [copy,GeneratorCoset.project,listGroup_map]
  intro z hz
  obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hz
  refine ⟨z.base 0,(stable_iff μ.ker (some x)).mp hx x rfl (hb 0),?_⟩
  exact Wreath.ext (funext fun i => congrArg z.base (Subsingleton.elim 0 i)) ho.symm

theorem in_top : Star.Inside (⊤ : Subgroup (Equiv.Perm (Fin 1))) (copy x) :=
  ⟨fun _ _ => Subgroup.mem_top _,Subgroup.mem_top _⟩

def single : Packet F c w :=
  h.one.submit (copy x) (copy y) le_rfl le_rfl GammaHat.of_subsingleton (in_top x) (in_top y)

theorem single_degree : (h.single x y).val.sourceDegree ≤ N^3 :=
  h.one.grade (copy x) (copy y) le_rfl le_rfl GammaHat.of_subsingleton (in_top x) (in_top y)

variable (z : (h.single x y).val.Reply)

def recover : Answer G :=
  let b := C.receive (copy x) (copy y) le_rfl h.one.limit R rels z
  shrink R (b.map (GeneratorCoset.project (Pair.base G)))

include hr in
theorem recover_exact (hx : Stable μ.ker x.solutions) (hy : Stable μ.ker y.solutions)
    (hz : (h.single x y).val.Good z) :
    Exact (h.recover R rels x y z) (x.solutions ∩ y.solutions) := by
  have he := C.receive_exact (copy x) (copy y) le_rfl h.one.limit R rels hr z hz.1
  rw [Set.preimage_inter,preimage_full _ _ (full x hx),preimage_full _ _ (full y hy),
    copy,copy,GeneratorCoset.project_correct,GeneratorCoset.project_correct,
    ← Set.image_inter Pair.base_embed.injective] at he
  exact (shrink_exact R _).trans ((projected_solutions (Pair.base G) _).trans
    ((congrArg (Set.image (Pair.base G)) he).trans (Pair.base_embed.image_image _)))

end Room
end GI.LogSquared.Wide
