module

public import GIMachine.First.Factor.Transport.Orbit

@[expose] public section

/-!
# Exact transport of stabilizer-chain repair

A failed search and a successful repair are both transported by
the same map. This preserves the choice of the first residual and
the order of every generator added during rebuilding.
-/

namespace GI.Sift.Transport

variable {G H X Y : Type} [Group G] [Group H] [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {ρ : RightAction G X} {σ : RightAction H Y}
    {f : G →* H} {e : X ≃ Y} (h : Transport ρ σ f e)
include h

theorem missing (xs : List X) (s : List G) (g : G) :
    (Sift.missing ρ xs s g).map f = Sift.missing σ (xs.map e) (s.map f) (f g) := by
  induction xs generalizing s g with
  | nil => rfl
  | cons x xs ih =>
    rw [Sift.missing,List.map_cons,Sift.missing]
    simp only [← h.orbitReps,← h.representative,h.equal]
    split
    · rw [ih,h.fixing,h.residual]
    · rfl

theorem scan (xs : List X) (s l : List G) :
    (Sift.scan ρ xs s l).map f = Sift.scan σ (xs.map e) (s.map f) (l.map f) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    unfold Sift.scan at *
    rw [List.map_cons,List.findSome?_cons,List.findSome?_cons,← h.missing]
    cases Sift.missing ρ xs s g
    · exact ih
    · rfl

theorem repair (xs : List X) (s : List G) :
    (Sift.repair ρ xs s).map f = Sift.repair σ (xs.map e) (s.map f) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [Sift.repair,List.map_cons]
    rw [← h.fixing,← h.stabilizerList,← h.scan]
    cases Sift.scan ρ xs (Sift.fixing ρ x s) (Sift.stabilizerList ρ x s)
    · exact ih _
    · rfl

theorem rebuild (xs : List X) (fuel : ℕ) (s : List G) :
    (Sift.rebuild ρ xs fuel s).map f = Sift.rebuild σ (xs.map e) fuel (s.map f) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [Sift.rebuild,Sift.rebuild,← h.repair]
    cases Sift.repair ρ xs s
    · rfl
    · exact ih _

theorem strongList (xs : List X) (s : List G) :
    (Sift.strongList ρ xs s).map f = Sift.strongList σ (xs.map e) (s.map f) := by
  rw [Sift.strongList,Sift.strongList,h.rebuild,List.length_map,Fintype.card_congr e]

theorem strip (xs : List X) (s : List G) (g : G) :
    f (Sift.strip ρ xs s g) = Sift.strip σ (xs.map e) (s.map f) (f g) := by
  induction xs generalizing s g with
  | nil => rfl
  | cons x xs ih =>
    rw [Sift.strip,List.map_cons,Sift.strip,ih,h.fixing,h.residual,h.orbitReps]

theorem fastPointwise (xs ys : List X) (s : List G) :
    (Sift.fastPointwise ρ xs ys s).map f =
      Sift.fastPointwise σ (xs.map e) (ys.map e) (s.map f) := by
  rw [Sift.fastPointwise,Sift.fastPointwise,h.fixMany,h.strongList,List.map_append]

theorem recover (xs ys : List X) (s : List G) (g : G) :
    f (Sift.recover ρ xs ys s g) = Sift.recover σ (xs.map e) (ys.map e) (s.map f) (f g) := by
  rw [Sift.recover,Sift.recover,map_mul,map_inv,h.strip,h.strongList,List.map_append]

end GI.Sift.Transport
