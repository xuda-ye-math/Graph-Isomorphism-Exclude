module

public import GIReduce.LogSquared.Positions.TreeDualFromSplit

@[expose] public section

/-!
# A restriction with small quotient retains every large coordinate
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Function
variable {G L I : Type} [Group G] [Group L] {T : I → Type} [∀ i, Group (T i)]
    {b : ℕ}

namespace Site
variable (s : Site G L T b)
    {H B : Type} [Group H] [Group B] (f : H →* G) (v : H →* B)
    (hv : v.ker ≤ s.K.comap f)

def restricted (hv : v.ker ≤ s.K.comap f) : v.ker →* s.K :=
  (f.comp v.ker.subtype).codRestrict _ (fun x => hv x.property)

def factors (hv : v.ker ≤ s.K.comap f) : v.ker →* ∀ i, T i :=
  s.p.comp (s.read.comp (s.restricted f v hv))

theorem preserves [Fintype I] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (hf : Surjective f) (hs : Small b B) :
    Surjective (s.factors f v hv) := by
  let U := s.E.comap f
  let g : U →* s.E := (f.comp U.subtype).codRestrict _ (fun x => x.property)
  have hg : Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := hf y.val
    exact ⟨⟨x,show f x ∈ s.E from hx.symm ▸ y.property⟩,Subtype.ext hx⟩
  intro t
  obtain ⟨x,hx⟩ := on_kernel (s.p.comp g) (v.comp U.subtype)
    (s.onto.comp hg) hs s.large t
  let y : v.ker := ⟨x.val.val,x.property⟩
  refine ⟨y,?_⟩
  change s.p (s.read (inclusion s.inside (g x.val))) = t
  rw [s.read_eq]
  exact hx
end Site

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

