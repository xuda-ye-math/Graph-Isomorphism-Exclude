module

public import GIReduce.Bound.LogSquared.Factors.Project

@[expose] public section

/-!
# The surviving factors act as commuting simple copies and remain transitive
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

theorem same_projection (x : Joint.Section d s H) (a b : x.U)
    (h : x.project a = x.project b) : x.action.toPerm (up x a) = x.action.toPerm (up x b) := by
  have hz := row_kernel x (a*b⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel])
  rwa [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at hz

theorem commute : Pairwise fun i j => ∀ g ∈ listGroup (lists z i), ∀ h ∈ listGroup (lists z j),
    Commute (x.action.toPerm g) (x.action.toPerm h) := by
  intro i j hij g hg h hh
  rw [generated] at hg hh
  obtain ⟨a,ha,rfl⟩ := hg
  obtain ⟨b,hb,rfl⟩ := hh
  have hi : x.project a ∈ (z.insert i).range := by rw [z.range]; exact ha
  have hj : x.project b ∈ (z.insert j).range := by rw [z.range]; exact hb
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  change x.action.toPerm (up x a) * x.action.toPerm (up x b) = _
  rw [← map_mul,← map_mul,← map_mul,← map_mul]
  apply same_projection
  rw [map_mul,map_mul,← hu,← hv]
  exact z.bundle.commute hij u v

abbrev active := retain x.action (family z)

theorem simple_copies : (active z).Copies x.action z.T :=
  copies x.action (family z) (survives z) (commute z)

theorem active_transitive :
    (x.action.comap ((active z).part Finset.univ).subtype).Transitive :=
  transitive x.action (family z) (covers_rows z)


end GI.LogSquared.Wide.Factors
end
