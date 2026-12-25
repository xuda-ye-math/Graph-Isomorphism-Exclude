module

public import GITheory.LogSquared.Positions.BlockImage

@[expose] public section

/-!
# Lifting a summand test without an extra marker
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}
variable {m : ℕ} (B : Linear.Blocks J m)
variable (p : J →* T)

theorem fixes_index (i : Fin m) (v : B.space i) (hv : v ≠ 0)
    (g : J) (hg : g.val v.val = v.val) : g ∈ B.fixer i := by
  change B.perm g i = i
  by_contra he
  have h := B.project_other (Ne.symm he) ⟨_,B.move g i v⟩
  change B.project i (g.val v.val) = 0 at h
  rw [hg,B.project_self] at h
  exact hv h

theorem local_lift (i : Fin m) (q : (B.restrict i).range →* T)
    (hq : Function.Surjective q)
    (he : ∀ a : B.fixer i, q ((B.restrict i).rangeRestrict a) = p a.val)
    (h : Sees q n) : Sees p n := by
  obtain ⟨l,hl,t,ht⟩ := h
  have hne : ∃ v ∈ l, v ≠ 0 := by
    by_contra! hz
    obtain ⟨g,hg⟩ := hq t
    exact ht g (fun v hv => by rw [hz v hv,map_zero]) hg
  obtain ⟨v,hv,hv'⟩ := hne
  refine ⟨l.map Subtype.val,by simpa using hl,t,?_⟩
  intro g hg
  have hfix (w) (hw : w ∈ l) : g.val w.val = w.val :=
    hg _ (List.mem_map.mpr ⟨w,hw,rfl⟩)
  let a : B.fixer i := ⟨g,fixes_index B i v hv' g (hfix v hv)⟩
  exact fun e => ht _ (fun w hw => Subtype.ext (hfix w hw)) ((he a).trans e)

end Test

end GI.LogSquared.Positions
end

