module

public import GITheory.LogSquared.Positions.Probes

@[expose] public section

/-!
# Appending a separating tuple to a frame in the same position
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I)

def probe (x : A.Frame) (i : I) (v : List (A.V i)) :=
  A.attach x (v.map (Sigma.mk i))

variable (x : A.Frame) {r : ℕ} (hx : A.length x ≤ 4*r)

include hx in
theorem base_allowed (m : ℕ) : A.allowed r m x :=
  ⟨x,[],hx,by simp,Or.inl rfl,rfl⟩

include hx in
theorem probe_allowed {m : ℕ} (i : I) (v : List (A.V i)) (h : v.length ≤ m) :
    A.allowed r m (A.probe x i v) := by
  refine ⟨x,_,hx,by simpa using h,Or.inr ⟨i,?_⟩,rfl⟩
  intro y hy
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
  rfl

theorem probe_iff (i : I) (v : List (A.V i)) (g : G) :
    g ∈ A.row (A.probe x i v) ↔
      g ∈ A.row x ∧ ∀ w ∈ v, (A.action i).act g w = w := by
  rw [A.row_eq,A.row_eq,Subgroup.mem_inf,Subgroup.mem_inf,Tests.mem,Tests.mem,Tests.mem,Tests.mem]
  simp only [probe,attach,List.mem_append,List.mem_map]
  constructor
  · rintro ⟨hv,hf⟩
    exact ⟨⟨fun w h => hv w (Or.inr h),hf⟩,
      fun w h => hv ⟨i,w⟩ (Or.inl ⟨w,h,rfl⟩)⟩
  rintro ⟨⟨hv,hf⟩,hl⟩
  refine ⟨?_,hf⟩
  rintro y (⟨w,hw,rfl⟩|hy)
  · exact hl _ hw
  exact hv _ hy

end Named

end GI.LogSquared.Positions
end

