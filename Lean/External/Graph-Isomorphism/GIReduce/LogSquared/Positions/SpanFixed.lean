module

public import GIReduce.LogSquared.Positions.SpanReduce

@[expose] public section

/-!
# Identifying the residual subgroup as precisely the independent heavy arrows
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
attribute [local instance] pointType
open GI.FiniteAlgebra.Transport
variable [Fintype ι] [DecidableEq G] {r : ℕ} (h : LinearLayout A w u r p)
    (s : List A.ambient) (B : Short A w u r)

omit [DecidableEq G] [Fintype ι] in
theorem core_iff (g : D.lifted.ambient) :
    g ∈ heavyCore D ↔ (∀ i, g.val.outer i = i) ∧
      ∀ i : Light A w u, g.val.base i.val = 1 := by
  constructor
  · intro hg
    have he (i : Light A w u) := (idle_iff D.lifted.action).mp
      (Subgroup.mem_iInf.mp (show g ∈ ⨅ j : Light A w u, idle D.lifted.action j.val from hg.2) i)
    refine ⟨fun i => ?_,fun i => (he i).2⟩
    rcases lt_or_ge (w (A.color i)) (Nat.clog 2 (u+2)) with hi|hi
    · exact (he ⟨i,hi⟩).1
    · exact main_names D ⟨g,hg.1⟩ ⟨i,hi⟩
  rintro ⟨ho,hl⟩
  exact ⟨Subgroup.mem_iInf.mpr (fun i => ho i.val),
    Subgroup.mem_iInf.mpr (fun i => (idle_iff _).mpr ⟨ho i.val,hl i⟩)⟩

omit [Fintype ι] [DecidableEq G] in
theorem core_unique {g k : heavyCore D}
    (h : ∀ i : Heavy A w u, g.val.val.base i.val = k.val.val.base i.val) : g = k := by
  have hg := (core_iff D _).mp g.property
  have hk := (core_iff D _).mp k.property
  refine Subtype.ext (Subtype.ext (Wreath.ext (funext fun i => ?_)
    (Equiv.Perm.ext fun i => (hg.1 i).trans (hk.1 i).symm)))
  rcases lt_or_ge (w (A.color i)) (Nat.clog 2 (u+2)) with hi|hi
  · exact (hg.2 ⟨i,hi⟩).trans (hk.2 ⟨i,hi⟩).symm
  · exact h ⟨i,hi⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

