module

public import GIReduce.Abelian.Types.LocalKernel

@[expose] public section

/-!
# Restoring the vector stabilizer over the identity

Only the successful top representative is needed to select a cell
in each row. Patching the restricted generators of these cells gives
an exact source kernel and a uniform output length bound.
-/

namespace GI.Abelian.Types.Projection.Recovery

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    {p : Projection H Q} (L : p.Recovery) (ρ : LinearRight F G V)

variable (M : Index ρ H → Index ρ H → Option (GeneratorCoset G))
    (x y : V)

def Exact : Prop := ∀ a b, (GeneratorCoset.interpret (M a b)).solutions = table ρ H x y a b

variable (p) in
def chosen (q : Q) (a : Index ρ H) := M a ((p.labels ρ).act a q)

variable [Finite V] [Fintype (Index ρ H)] [DecidableEq (Index ρ H)]
    (rows : List (Index ρ H)) (q : Q)

def patches : List (p.enlarged ρ) :=
  rows.flatMap fun a => (L.kernel (chosen p ρ M q a)).map (p.patch ρ a)

theorem patches_length (m : ℕ) (h : ∀ a b u, M a b = some u → u.generators.length ≤ m) :
    (L.patches ρ M rows q).length ≤ rows.length * (m + L.extra) := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    rw [patches,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,add_comm (s.length * _)]
    exact Nat.add_le_add (L.kernel_length _ m (h a _)) ih

variable (h : Exact ρ M x y) (hq : q ∈ Matches (p.labels ρ) (p.projected ρ x y))

include h hq in
theorem patches_eq (hr : ∀ a, a ∈ rows) :
    listGroup (L.patches ρ M rows q) = p.source ρ x ⊓ (p.top ρ).ker := by
  let s := fun a => L.kernel (chosen p ρ M q a)
  have hg (a : Index ρ H) (g : H) :
      g ∈ listGroup (s a) ↔ ρ.act g.val (column a x).val = (column a x).val :=
    L.local_kernel (h a _) (hq a) g
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hz
    obtain ⟨g,hg',rfl⟩ := List.mem_map.mp ha
    exact (p.patch_fixed ρ a g x).mpr ((hg a g).mp (Subgroup.subset_closure hg'))
  · apply p.source_le
    intro a g he
    have hs : listGroup (s a) ≤ (listGroup (L.patches ρ M rows q)).comap (p.patch ρ a) := by
      apply (Subgroup.closure_le _).mpr
      intro z hz
      exact Subgroup.subset_closure (List.mem_flatMap.mpr ⟨a,hr a,List.mem_map.mpr ⟨z,hz,rfl⟩⟩)
    exact hs ((hg a g).mpr he)

end GI.Abelian.Types.Projection.Recovery
