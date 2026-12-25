module

public import Isomorphism.First.Quartic.Ordinary.Comparisons.Control
public import Isomorphism.First.Quartic.Aligned.Joined.Bus

@[expose] public section

/-!
# A short-only channel inside the ordinary comparison

An empty child log determines the entire physical trace: it consists
of the indicated short requests, in order. This lets the stabilizing
loop use its original channel while the final meeting still admits
a recursive child. The register at 34+k always retains its saved word.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.RowJoined

open GI.RAM GI.RAM.QuarticJoined GI.Tasks GI.Quartic.Joined
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

universe n i

variable {B : Branch.{n,i,0}} {Q : Type} {R : Q → Type}
    {W : Wire B R} {P : B.Program R} {f : ∀ z, R z} {x : B.Node} {k d : ℕ}
    {b q : Block} {u v : Bits} {l : List (B.Child x)} {r : List Q}
    {limit cost : ℕ}

def channel (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) (x : B.Node)
    (k d : ℕ) (w : Bits) : Bus (5+k) (Context k d) (Wire.Label B Q x) Q where
  channel := W.channel P f x k d
  base a := a.base.set (34+k) w
  free a j hj := by
    rw [State.set_other _ (show j ≠ 34+k by omega)]
    exact a.ports.2 j (by omega)
  clean := fun v => held_clean rfl v w
  trace z := [.inr z]
  cost _ := 0

private theorem external (z : List (Wire.Label B Q x))
    (h : z.filterMap Sum.getLeft? = []) :
    (z.flatMap (Wire.requests P f x)).flatMap (fun y => [Sum.inr y]) = z := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    cases a with
    | inl y => simp [List.filterMap] at h
    | inr y =>
      change z.filterMap Sum.getLeft? = [] at h
      simp only [List.flatMap_cons,Wire.requests,List.singleton_append,ih h]

private theorem free (r : List Q) : (r.map (fun _ => 0 : Q → ℕ)).sum = 0 := by
  induction r with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih,Nat.add_zero]

theorem short (h : Run W P f x k d b u v [] r limit cost) (w : Bits) (hw : w.length ≤ limit) :
    (channel W P f x k d w).Runs b u v r cost := by
  obtain ⟨z,hz,hr,h⟩ := h
  obtain ⟨m,eval,hm⟩ := h w hw
  have e := external (P := P) (f := f) z hz
  rw [hr] at e
  refine ⟨m,?_,hm.trans (Nat.le_add_right _ _)⟩
  rw [← e] at eval
  exact eval

theorem lift (h : ∀ w : Bits, w.length ≤ limit →
    (channel W P f x k d w).Runs b u v r cost) :
    Run W P f x k d b u v [] r limit cost := by
  refine ⟨r.flatMap (fun y => [Sum.inr y]),?_,?_,?_⟩
  · clear h
    induction r with
    | nil => rfl
    | cons a r ih => exact ih
  · clear h
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [List.flatMap_cons,List.singleton_append,Wire.requests,ih]
  intro w hw
  obtain ⟨m,eval,hm⟩ := h w hw
  change m ≤ cost + (r.map (fun _ => 0)).sum at hm
  rw [free,Nat.add_zero] at hm
  exact ⟨m,eval,hm⟩

theorem absent (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) (x : B.Node)
    (q : Block) (k d limit cost : ℕ) :
    Run W P f x k d (Pipeline.whenPresent q) [false] [false] [] [] limit (2+cost) := by
  apply lift
  intro w _
  exact (((channel W P f x k d w).skip [false]).no q).le (by omega)

theorem present (h : Run W P f x k d b u v l r limit cost) :
    Run W P f x k d (Pipeline.whenPresent b) (true :: u) v l r limit (3+cost) := by
  obtain ⟨z,hz,hr,h⟩ := h
  refine ⟨z,hz,hr,fun w hw => ?_⟩
  obtain ⟨m,eval,hm⟩ := h w hw
  have pop : Eval (W.channel P f x k d) Pipeline.discard
      (held (true :: u) w) (held u w) [] 1 :=
    .basic (fun _ => OrdinaryControl.discard_run _ _ _) (held_clean rfl _ _)
  exact ⟨_,.branch (f := true) (fun _ => by simp [Test.eval,held]) (pop.seq eval),by omega⟩

end GI.Quartic.OrdinaryRAM.Regular.Comparison.RowJoined
