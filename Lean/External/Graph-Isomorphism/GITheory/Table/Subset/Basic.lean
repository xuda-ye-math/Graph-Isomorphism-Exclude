module

public import GITheory.Table.Closure
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Rectangular constraints on subset rows

The entry indexed by i and j need not impose the movement i ↦ j.
Movement is tested by evaluating the entry at j = i^g. Keeping these
conditions separate makes it possible to group coordinates without
additional intersection calls.
-/

namespace GI.Tables.Subset

variable {G X : Type*} [Group G] (ρ : RightAction G X)

def action : RightAction G (Finset X) where
  act I g := I.map (ρ.actEquiv g).toEmbedding
  act_one I := by
    ext x
    simp only [Finset.mem_map,Equiv.coe_toEmbedding,RightAction.actEquiv_apply,
      RightAction.act_one,exists_eq_right]
  act_mul I g h := by
    ext x
    simp only [Finset.map_map,Finset.mem_map,Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding,RightAction.actEquiv_apply,RightAction.act_mul]

theorem mem_act {I : Finset X} {x : X} {g : G} :
    x ∈ (action ρ).act I g ↔ ∃ i ∈ I, ρ.act i g = x := Finset.mem_map

theorem act_mem {I : Finset X} {x : X} (hx : x ∈ I) (g : G) :
    ρ.act x g ∈ (action ρ).act I g := (mem_act _).mpr ⟨x,hx,rfl⟩

theorem card_act (I : Finset X) (g : G) : ((action ρ).act I g).card = I.card :=
  Finset.card_map _

theorem act_union [DecidableEq X] (I J : Finset X) (g : G) :
    (action ρ).act (I ∪ J) g = (action ρ).act I g ∪ (action ρ).act J g :=
  Finset.map_union _ _

theorem act_empty (g : G) : (action ρ).act ∅ g = ∅ := Finset.map_empty _

theorem act_singleton (x : X) (g : G) :
    (action ρ).act {x} g = {ρ.act x g} := Finset.map_singleton _ _

variable (T : Table G X)

def Exact (I J : Finset X) : Set G :=
  {g | (action ρ).act I g = J ∧ ∀ i ∈ I, g ∈ T i (ρ.act i g)}

theorem exact_empty : Exact ρ T ∅ ∅ = Set.univ :=
  Set.eq_univ_of_forall fun g => ⟨act_empty _ _,by simp⟩

theorem exact_singleton (i j : X) (g : G) :
    g ∈ Exact ρ T {i} {j} ↔ ρ.act i g = j ∧ g ∈ T i j := by
  simp only [Exact,Set.mem_ofPred_eq,act_singleton,Finset.singleton_inj,Finset.mem_singleton,forall_eq]
  exact and_congr_right fun h => by rw [h]

theorem exact_rectangle (h : Rectangle T) : Rectangle (Exact ρ T) := by
  intro I I' J J' g a b hg ha hb
  refine ⟨(action ρ).act_ternary hg.1 ha.1 hb.1,?_⟩
  intro i hi
  let i' := ρ.act (ρ.act i g) a⁻¹
  have he : i' ∈ I' := by
    have hm : ρ.act i g ∈ J := hg.1 ▸ act_mem ρ hi g
    have hv := act_mem ρ hm a⁻¹
    rw [← ha.1,RightAction.act_inv] at hv
    exact hv
  have hm : a ∈ T i' (ρ.act i g) := by simpa [i'] using ha.2 i' he
  rw [ρ.act_mul,ρ.act_mul]
  exact h (hg.2 _ hi) hm (hb.2 _ he)

end GI.Tables.Subset
