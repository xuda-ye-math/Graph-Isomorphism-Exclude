module

public import GIReduce.Vector.Homogeneous.Enumeration.Padding.Order
public import GIReduce.Table.Label.ActiveOrbit

@[expose] public section

/-!
# The active subset and local choices after padding

The new points are inactive. The original active set and its stabilizer
therefore determine exactly the same row. Empty auxiliary clusters have
trivial local images and never enlarge the support used for bisection.
-/

namespace GI.Vector.Homogeneous.Terminal.Padding

open GI.Tables GI.Tables.Label GI.Tables.Label.Marking GI.Tables.Label.Columns

variable {H : Type} [Group H] {n m : ℕ}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (p : Layer ρ σ) (d v : ℕ)


variable {A : Finset (Fin n)} {u k : ℕ}

def active (m v : ℕ) (A : Finset (Fin n)) : Finset (Fin (n + extra v m)) :=
  A.map ⟨_,Join.left_injective _⟩

theorem active_count : (active m v A).card = A.card := Finset.card_map _

theorem cluster_count (j : Fin m) :
    ((active m v A).filter (fun x => (layer p d v).parent x = Join.left m j)).card ≤
      (A.filter (fun x => p.parent x = j)).card := by
  rw [← active_count (m := m) (v := v) (A := A.filter (fun x => p.parent x = j))]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp ha
  exact Finset.mem_map.mpr ⟨y,Finset.mem_filter.mpr
    ⟨hy,Join.left_injective _ ((parent_original p d v y).symm.trans hb)⟩,rfl⟩

theorem mixed (hk : d ≤ k) (h : Mixed p A d u) :
    Mixed (layer p d v) (active m v A) k u := by
  intro j
  rcases Join.cases j with ⟨a,rfl⟩|⟨a,rfl⟩
  · rcases h a with ho|⟨hs,ha⟩
    · exact Or.inl ((order_left p d v a).trans ho)
    exact Or.inr ⟨(short p d v a hs).trans (by omega), (cluster_count _ _ _ _).trans ha⟩
  exact Or.inl ((order_right p d v a).trans (Nat.one_le_pow _ _ (by decide)))

def Decisions (p : Layer ρ σ) (d k : ℕ) : Prop :=
  ∀ j, (p.children j).points.length ≤ d ∨ (k < (p.children j).points.length ∧
    Nat.card (p.children j).action.toPerm.range ≤ 2 ^ (p.children j).points.length)

theorem decisions (hk : k ≤ v) (hu : u ≤ v) (h : Mixed p A d u) :
    Decisions (layer p d v) d k := by
  intro j
  rcases Join.cases j with ⟨a,rfl⟩|⟨a,rfl⟩
  · by_cases hs : (p.children a).points.length ≤ d
    · exact Or.inl (short p d v a hs)
    have hl := long p d v (Join.left m a)
    rw [route_left,ite_eq_right hs] at hl
    have ho := (h a).resolve_right fun h => hs h.1
    exact Or.inr ⟨by omega,((order_left p d v a).trans ho).trans
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hl := long p d v (Join.right m a)
  rw [route_right] at hl
  exact Or.inr ⟨by omega,(order_right p d v a).trans (Nat.one_le_pow _ _ (by decide))⟩

theorem preserves {B : Subgroup H} (h : Preserves ρ B A) :
    Preserves (points ρ σ v) B (active m v A) := by
  apply preserves_of_act
  intro g hg y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  exact Finset.mem_map.mpr ⟨_,h.act_mem hx hg,(act_original v _ _).symm⟩

theorem fixes :
    (points ρ σ v).atPoints (active m v A) ≤ ρ.atPoints A := by
  intro g hg
  apply (RightAction.mem_atPoints _ _ _).mpr
  intro x hx
  apply Join.left_injective (extra v m)
  rw [← Join.act_left ρ (copies (fun _ : Fin (v+1) => MonoidHom.id H) (parents σ))]
  exact (RightAction.mem_atPoints _ _ _).mp hg _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩)

theorem kernel {B : Subgroup H} (hρ : B ≤ ρ.toPerm.ker) (hσ : B ≤ σ.toPerm.ker) :
    B ≤ (points ρ σ v).toPerm.ker := by
  intro g hg
  apply (RightAction.ker_iff_fixed _ _).mpr
  intro x
  rcases cases v x with ⟨x,rfl⟩|⟨i,j,rfl⟩
  · rw [act_original,(ρ.ker_iff_fixed _).mp (hρ hg)]
  rw [act_inert]
  apply congrArg (inert (n := n) v i)
  rcases Join.cases j with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [parents,Join.act_left,(σ.ker_iff_fixed _).mp (hσ hg)]
  rw [parents,Join.act_right,(σ.ker_iff_fixed _).mp (hσ hg)]

end GI.Vector.Homogeneous.Terminal.Padding
