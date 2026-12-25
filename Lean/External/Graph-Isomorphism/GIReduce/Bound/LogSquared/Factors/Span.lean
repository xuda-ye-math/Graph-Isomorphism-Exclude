module

public import GIReduce.Bound.LogSquared.Factors.Family

@[expose] public section

/-!
# All conjugate lists together generate the full upper subgroup
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {x : Joint.Section d s H} (z : x.Seed)

theorem total : (family z).part Finset.univ = x.D := by
  let P := (family z).part Finset.univ
  let V := P.comap (up x)
  have contains (i : z.Index) (g : x.U) (hg : x.project g ∈ z.moved (z.pos i)) : g ∈ V :=
    (family z).contains (Finset.mem_univ i) ((lifted z i g).mpr hg)
  have hk : x.project.ker ≤ V := by
    intro g hg
    apply contains ⟨0,z.positive⟩
    rw [MonoidHom.mem_ker.mp hg]
    exact Subgroup.one_mem _
  have he : V.map x.project = ⊤ := by
    apply z.span
    intro i
    rw [z.range]
    intro y hy
    obtain ⟨g,rfl⟩ := x.onto y
    exact ⟨g,contains i g hy,rfl⟩
  have ht := Subgroup.comap_map_eq_self hk
  rw [he,Subgroup.comap_top] at ht
  apply le_antisymm
  · apply ((family z).part_le _ _).mpr
    intro i _
    change listGroup (lists z i) ≤ _
    rw [generated]
    rintro _ ⟨g,_,rfl⟩
    exact g.property
  intro g hg
  exact (show (⟨g.val,hg⟩ : x.U) ∈ V from ht ▸ Subgroup.mem_top _)

theorem covers_rows :
    (x.action.comap ((family z).part Finset.univ).subtype).Transitive := by
  rw [total]
  intro i j
  obtain ⟨a,ha,hi⟩ := x.transitive_upper i
  obtain ⟨b,hb,hj⟩ := x.transitive_upper j
  refine ⟨⟨a⁻¹ * b,x.D.mul_mem (x.D.inv_mem ha) hb⟩,?_⟩
  change x.action.act i (a⁻¹ * b) = j
  rw [← hi,x.action.act_mul,x.action.act_inv,hj]


end GI.LogSquared.Wide.Factors
end
