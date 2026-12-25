module

public import GIReduce.Bound.LogSquared.Factors.Span

@[expose] public section

/-!
# Each list group maps onto the seed, with kernel invisible on the rows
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

theorem row_kernel (x : Joint.Section d s H) (g : x.U) (hg : x.project g = 1) :
    x.action.toPerm (up x g) = 1 := by
  have hb : g ∈ x.project.ker := MonoidHom.mem_ker.mpr hg
  rw [x.projection_ker] at hb
  apply MonoidHom.mem_ker.mp
  apply (x.action.ker_iff_fixed _).mpr
  intro i
  apply x.children.injective
  change x.children.atRow (x.children.action.act i (up x g)) = _
  rw [x.children.equivariant]
  exact (x.source.ker_iff_fixed g.val).mp (x.kernel hb) _

def lower (i : z.Index) : listGroup (lists z i) →* x.U where
  toFun g := ⟨g.val.val,by
    have h := (family z).contains (Finset.mem_univ i) g.property
    rw [total] at h
    exact h⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def quotient (i : z.Index) : listGroup (lists z i) →* z.T :=
  ((x.shift (z.pos i)).symm.toMonoidHom.comp (x.project.comp (lower z i))).codRestrict z.T (by
    intro g
    have h := (lifted z i (lower z i g)).mp g.property
    rw [z.moved_eq] at h
    obtain ⟨a,ha,he⟩ := h
    change (x.shift (z.pos i)).symm (x.project (lower z i g)) ∈ z.T
    rw [← he,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
    exact ha)

theorem project_spec (i : z.Index) (g : listGroup (lists z i)) :
    z.insert i (quotient z i g) = x.project (lower z i g) :=
  (x.shift (z.pos i)).apply_symm_apply _

theorem survives (i : z.Index) : Survives (T := z.T) x.action (family z) i := by
  refine ⟨quotient z i,?_,?_⟩
  · intro t
    obtain ⟨g,hg⟩ := x.onto (z.insert i t)
    have hm : up x g ∈ listGroup (lists z i) := by
      rw [lifted,hg,← z.range]
      exact ⟨_,rfl⟩
    refine ⟨⟨_,hm⟩,z.bundle.mono i ?_⟩
    exact (project_spec z i _).trans hg
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply row_kernel x (lower z i g)
  exact (project_spec z i g).symm.trans ((congrArg (z.insert i) (MonoidHom.mem_ker.mp hg)).trans
    (map_one _))


end GI.LogSquared.Wide.Factors
end
