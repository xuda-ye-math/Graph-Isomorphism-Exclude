module

public import GIReduce.Bound.LogSquared.Factors.Lifts

@[expose] public section

/-!
# The lifted factors are permuted by the parent and fix their own indices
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

theorem fixed_slots (g : x.U) (i : z.Index) : (slots z).act i (up x g) = i := by
  apply z.unique
  have hle : z.moved (z.pos ((slots z).act i (up x g))) ≤ z.moved (z.pos i) := by
    rw [slots_spec]
    change (z.moved (z.pos i)).map (x.shift g.val).toMonoidHom ≤ _
    rintro _ ⟨a,ha,rfl⟩
    exact (inferInstance : (z.moved (z.pos i)).Normal).conj_mem a ha (x.project g)⁻¹
  exact ((z.moved_minimal _).minimal _ inferInstance hle).resolve_left
    (z.moved_minimal _).nontrivial

theorem permuted (i : z.Index) (g h : x.acting) (hh : h ∈ listGroup (lists z i)) :
    g⁻¹ * h * g ∈ listGroup (lists z ((slots z).act i g)) := by
  rw [generated] at hh
  obtain ⟨a,ha,rfl⟩ := hh
  have he : g⁻¹ * up x a * g = up x (x.move g.val a) := by
    apply Subtype.ext
    change g.val⁻¹ * a.val * g.val = (MulAut.conjNormal g.val⁻¹ a).val
    rw [MulAut.conjNormal_apply,inv_inv]
  rw [he,lifted,x.move_project,slots_spec]
  exact Subgroup.mem_map_of_mem (x.shift g.val).toMonoidHom ha

def family : Star.Flags.Parts (slots z) where
  gens := lists z
  permuted := permuted z
  fixed i := by
    rw [generated]
    rintro _ ⟨a,_,rfl⟩
    exact ((slots z).ker_iff_fixed _).mpr (fixed_slots z a)


end GI.LogSquared.Wide.Factors
end
