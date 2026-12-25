module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixBuild

@[expose] public section

/-! # The flattened table returns the first matching representative of the requested frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

section Cache
variable {G K I : Type} [Group G] [Group K] (A : Named G I)
    (D : Prefix.Data A K) (N : ℕ) (f : ∀ p : Pair (G × K), p.Reply)
    [DecidableEq A.Frame] [DecidableEq G]

theorem find_block {Y Z : Type} [DecidableEq Y] (s : List Y) (l : Y → List Z)
    (x : Y) (q : Z → Bool) (hx : x ∈ s) :
    ((s.flatMap fun y => (l y).map (fun w => (y,w))).find?
      (fun p => decide (p.1 = x) && q p.2)) =
      ((l x).find? q).map (fun w => (x,w)) := by
  have miss (t : List Y) (h : (l x).find? q = none) :
      ((t.flatMap fun y => (l y).map fun w => (y,w)).find?
        (fun p => decide (p.1 = x) && q p.2)) = none := by
    rw [List.find?_eq_none] at h ⊢
    intro p hp
    obtain ⟨y,_,hs⟩ := List.mem_flatMap.mp hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    by_cases e : y = x
    · subst y
      simpa using h w hw
    · simp [e]
  induction s with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.flatMap_cons,List.find?_append,List.find?_map]
    by_cases he : y = x
    · subst y
      simp only [Function.comp_def,decide_true,Bool.true_and]
      cases e : (l x).find? q with
      | some w => rfl
      | none => exact miss ys e
    · have nil' : (l y).find? ((fun p : Y × Z => decide (p.1 = x) && q p.2) ∘
          (fun w => (y,w))) = none := by
        apply List.find?_eq_none.mpr
        intro z _
        simp [he]
      rw [nil']
      exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm he))

end Cache

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
