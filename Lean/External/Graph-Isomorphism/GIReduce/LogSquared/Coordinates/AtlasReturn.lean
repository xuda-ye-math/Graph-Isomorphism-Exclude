module

public import GIReduce.LogSquared.Coordinates.AtlasFaithful
public import GITheory.Bound.Intersection.ComputedLifts

@[expose] public section

/-!
# Recovering the complete preimage of a mixed answer by paired sifting
-/

namespace GI.LogSquared.Coordinates


noncomputable section
open GI.Position.Batches.Mixed GI.Vector.Coordinates Equiv
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    (A : Layout G X ι) (w : ι → ℕ) (u p : ℕ)

namespace Atlas
variable {A w u p} (D : Atlas A w u p)

open GI.FiniteAlgebra GI.Faithful
variable [DecidableEq X] [DecidableEq G]
    {H : Type} [Group H] {m : ℕ} (π : H →* Perm (Fin m))
    (hπ : Function.Injective π) (f : H →* A.ambient) (s : List H)
    (hs : listGroup s = ⊤)

def paired : Lifts f (listGroup s) :=
  Lifts.compute π (ChartNumber.perm A D.chart D.positionOrder) hπ (ChartNumber.faithful A D.chart D.positionOrder) f s

include hs in
theorem paired_exact : listGroup (D.paired π hπ f s).kernel = f.ker := by
  rw [(D.paired π hπ f s).kernel_eq,hs,top_inf_eq]

theorem paired_size [Finite G] {r : ℕ} (h : LinearLayout A w u r p) :
    (D.paired π hπ f s).kernel.length ≤
      s.length + (u * 2^(r^2) + m) * (m + u * 2^(r^2)) := by
  have hn := ChartNumber.length A D.chart D.positionOrder h
  exact (Lifts.kernelList_length π (ChartNumber.perm A D.chart D.positionOrder) hπ f s).trans
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right hn m)
      (Nat.add_le_add_left hn m)) _)

variable {b : ℕ} (test : A.ambient → Prop)

def back (ans : Dispatch.Result (hits (s.map f) test) 0 b) :
    Dispatch.Result {g | test (f g)} 0 b where
  answer := (D.paired π hπ f s).pullAnswer 1 ans.answer
  correct := by
    have hu : RightSet (listGroup s) 1 = Set.univ := by
      ext g
      rw [mem_rightSet,hs]
      exact iff_of_true (Subgroup.mem_top _) (Set.mem_univ _)
    have ht : hits (s.map f) test ⊆ f '' RightSet (listGroup s) 1 := by
      rw [hu,Set.image_univ]
      intro g hg
      have h := hg.1
      rw [listGroup_map,hs,Subgroup.map_top] at h
      exact h
    have he := (D.paired π hπ f s).pullAnswer_exact 1 ans.answer (ans.correct.le.trans ht)
    rw [hu,Set.univ_inter] at he
    refine he.trans ((congrArg (fun T => f ⁻¹' T) ans.correct).trans ?_)
    ext g
    constructor
    · exact fun h => h.2
    intro hg
    exact ⟨by rw [listGroup_map,hs,Subgroup.map_top]; exact ⟨g,rfl⟩,hg⟩
  work := ans.work
  bound := ans.bound

def compare (ans : Dispatch.Result
    (hits (D.raised (s.map f)) (test ∘ D.projection)) 0 b) :
    Dispatch.Result {g | test (f g)} 0 b :=
  D.back π hπ f s hs test (D.descend _ test ans)

end Atlas
end
end GI.LogSquared.Coordinates
