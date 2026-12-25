module

public import GIReduce.Bound.LogSquared.Factors.Slots

@[expose] public section

/-!
# Generator lists for the lifted simple factors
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

abbrev up (x : Joint.Section d s H) : x.U →* x.acting :=
  Subgroup.inclusion x.inside_parent

def lists (i : z.Index) : List x.acting :=
  (z.gens.map (x.move (z.pos i)).toMonoidHom).map (up x)

theorem short (i : z.Index) : (lists z i).length ≤ s^2 := by
  rw [lists,List.length_map,List.length_map]
  exact z.short

theorem pulled (g : H) :
    z.K.map (x.move g).toMonoidHom = (z.moved g).comap x.project := by
  rw [← z.pull,z.moved_eq]
  ext a
  obtain ⟨b,rfl⟩ := (x.move g).surjective a
  rw [Subgroup.mem_comap,x.move_project]
  constructor
  · rintro ⟨y,hy,he⟩
    have e := (x.move g).injective he
    subst y
    exact Subgroup.mem_map_of_mem _ hy
  rintro ⟨y,hy,he⟩
  have e := (x.shift g).injective he
  subst y
  exact Subgroup.mem_map_of_mem _ hy

theorem generated (i : z.Index) : listGroup (lists z i) =
    ((z.moved (z.pos i)).comap x.project).map (up x) := by
  rw [lists,listGroup_map,listGroup_map,z.generated,pulled]

theorem lifted (i : z.Index) (g : x.U) :
    up x g ∈ listGroup (lists z i) ↔ x.project g ∈ z.moved (z.pos i) := by
  rw [generated]
  constructor
  · rintro ⟨a,ha,he⟩
    have e : a = g := Subtype.ext (congrArg (fun b : x.acting => b.val) he)
    subst a
    exact ha
  exact fun hg => Subgroup.mem_map_of_mem _ hg


end GI.LogSquared.Wide.Factors
end
