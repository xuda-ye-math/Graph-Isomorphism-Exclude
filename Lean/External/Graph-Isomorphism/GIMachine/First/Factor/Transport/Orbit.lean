module

public import GIMachine.First.Naturality
public import GITheory.Group.Sift.Transport

@[expose] public section

/-!
# Exact change of the point and generator domains

The point map is an equivalence, so the loop bound given by the
cardinality is preserved. No injectivity of the homomorphism on
group elements is needed for the ordered orbit and sifting lists.
-/

namespace GI.Sift

variable {G H X Y : Type} [Group G] [Group H]

def Transport (ρ : RightAction G X) (σ : RightAction H Y)
    (f : G →* H) (e : X ≃ Y) : Prop :=
  ∀ x g, e (ρ.act x g) = σ.act (e x) (f g)

namespace Transport

variable {ρ : RightAction G X} {σ : RightAction H Y}
    {f : G →* H} {e : X ≃ Y} (h : Transport ρ σ f e)
include h

theorem equal (x : X) (g r : G) :
    σ.act (e x) (f g) = σ.act (e x) (f r) ↔ ρ.act x g = ρ.act x r := by
  rw [← h x g,← h x r,e.injective.eq_iff]

theorem fixed (x : X) (g : G) :
    σ.act (e x) (f g) = e x ↔ ρ.act x g = x := by
  rw [← h x g,e.injective.eq_iff]

variable [DecidableEq X] [DecidableEq Y]

theorem prune (x : X) (l : List G) :
    (Sift.prune ρ x l).map f = Sift.prune σ (e x) (l.map f) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [Sift.prune,List.map_cons,List.map_cons,Sift.prune,← ih,List.filter_map]
    simp only [Function.comp_def,ne_eq,h.equal]

theorem stages (x : X) (s : List G) (n : ℕ) :
    (Sift.stages ρ x s n).map f = Sift.stages σ (e x) (s.map f) n := by
  induction n with
  | zero => simp [Sift.stages]
  | succ n ih => rw [Sift.stages,Sift.stages,h.prune,expand_map,ih]

theorem fixing (x : X) (s : List G) :
    (Sift.fixing ρ x s).map f = Sift.fixing σ (e x) (s.map f) := by
  simp only [Sift.fixing,List.filter_map,Function.comp_def,h.fixed]

theorem fixMany (xs : List X) (s : List G) :
    (Sift.fixMany ρ xs s).map f = Sift.fixMany σ (xs.map e) (s.map f) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [Sift.fixMany,List.map_cons,Sift.fixMany,ih,h.fixing]

theorem find (x : X) (s : List G) (g : G) :
    (s.find? (fun r => decide (ρ.act x r = ρ.act x g))).map f =
      (s.map f).find? (fun r => decide (σ.act (e x) r = σ.act (e x) (f g))) := by
  induction s with
  | nil => rfl
  | cons r s ih =>
    rw [List.map_cons,List.find?_cons,List.find?_cons]
    simp only [h.equal]
    split
    · rfl
    · exact ih

theorem representative (x : X) (s : List G) (g : G) :
    f (Sift.representative ρ x s g) =
      Sift.representative σ (e x) (s.map f) (f g) := by
  rw [Sift.representative,Sift.representative,← h.find]
  simp only [h.fixed]
  split
  · exact map_one _
  · generalize s.find? _ = z
    cases z
    · exact map_one _
    · rfl

theorem residual (x : X) (s : List G) (g : G) :
    f (Sift.residual ρ x s g) = Sift.residual σ (e x) (s.map f) (f g) := by
  rw [Sift.residual,Sift.residual,map_mul,map_inv,h.representative]

theorem schreierList (x : X) (s r : List G) :
    (Sift.schreierList ρ x s r).map f = Sift.schreierList σ (e x) (s.map f) (r.map f) := by
  rw [Sift.schreierList,Sift.schreierList,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro y _
  simp only [← letters_map,List.map_map,Function.comp_def,h.residual,map_mul]

variable [Fintype X] [Fintype Y]

theorem orbitReps (x : X) (s : List G) :
    (Sift.orbitReps ρ x s).map f = Sift.orbitReps σ (e x) (s.map f) := by
  rw [Sift.orbitReps,Sift.orbitReps,h.stages,Fintype.card_congr e]

theorem stabilizerList (x : X) (s : List G) :
    (Sift.stabilizerList ρ x s).map f = Sift.stabilizerList σ (e x) (s.map f) := by
  rw [Sift.stabilizerList,Sift.stabilizerList,h.schreierList,h.orbitReps]

end Transport

end GI.Sift
