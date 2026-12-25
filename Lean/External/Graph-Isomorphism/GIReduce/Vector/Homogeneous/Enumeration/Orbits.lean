module

public import GIReduce.Vector.Homogeneous.Enumeration.Hierarchy

@[expose] public section

/-!
# Combining visible orbits

Each occurrence of an orbit contributes its full trace. The cost
estimate uses a common bound independent of all chosen answers.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L : Type} [Group G] [Group L] {d k s e b : ℕ}
    {μ : G →* L} {r : Rates} (M : Service d r e b)
    (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L) (hv : Visible μ t)

def orbitCalls : Orbit.Family r R t := fun i =>
  let n := (t.orbit R i).rows
  .charge ((n ^ 2 * (t.measure R + 1)) * t.measure R ^ r.operation)
    (hierarchy M R t hd hk hg (t.hierarchy R i) (Forest.orbit_le R t i)
      (orbit_fixed R t hv i) (Tree.compress R (t.orbit R i).cell))

def program : Cmd R r t (Answer G) :=
  .charge (t.buildUnits R * t.measure R ^ r.operation)
    (Orbit.combine (by omega) (orbitCalls M R t hd hk hg hv))

theorem orbit_safe (i : Fin t.rows) : Guarded d μ (orbitCalls M R t hd hk hg hv i) := by
  apply Guarded.charge
  apply hierarchy_safe
  · rw [Tree.compress_exact]
    exact (t.orbit R i).compatible
  rw [Rows,Tree.compress_exact]
  exact orbit_rows R t hv i

theorem orbit_correct (f : Replies R r t) : Orbit.Correct (orbitCalls M R t hd hk hg hv) f := by
  intro i h
  let c := (t.orbit R i).cell
  let T := t.hierarchy R i
  have hc : Compatible (t.orbit R i).action (entries (Tree.compress R c)) := by
    rw [Tree.compress_exact]
    exact (t.orbit R i).compatible
  have he := hierarchy_exact M R t hd hk hg (Forest.orbit_le R t i) (orbit_fixed R t hv i)
    (Tree.compress R c) T f hc h
  rw [Tree.compress_exact] at he
  exact ⟨he,hierarchy_compact M R t hd hk hg _ _ _ T f (Tree.compress_small R c)⟩

theorem loop_safe (l : List (Fin t.rows)) (x : Answer G)
    (hx : Stable μ.ker (GeneratorCoset.interpret x).solutions) :
    Guarded d μ (Orbit.loop (by omega) (orbitCalls M R t hd hk hg hv) l x) := by
  induction l generalizing x with
  | nil => exact Guarded.done _
  | cons i l ih =>
    have hs : Stable μ.ker (t.orbit R i).solutions :=
      (orbit_rows R t hv i).matches (orbit_fixed R t hv i)
    rw [Orbit.loop]
    refine Guarded.bind (Guarded.charge (Guarded.bind (orbit_safe M R t hd hk hg hv i) ?_)) ?_
    · intro f h
      apply Guarded.pairs (by omega) (OnlyPairs.meet _ _ _ _ _ _)
      apply Safe.meet _ _ _ _ hx
      rw [shrink_exact,(orbit_correct M R t hd hk hg hv f i h).1]
      exact hs
    intro f h
    apply ih
    rw [show _ = _ from Orbit.step_exact _ _ f (orbit_correct M R t hd hk hg hv f) i x h]
    exact fun _ _ hy hz => ⟨hx hy.1 hz,hs hy.2 hz⟩

theorem program_safe : Guarded d μ (program M R t hd hk hg hv) :=
  Guarded.charge (Guarded.charge (loop_safe M R t hd hk hg hv _ _ (fun _ _ _ _ => Orbit.start_exact _ _)))

theorem program_correct (f : Replies R r t) (h : Valid f (program M R t hd hk hg hv)) :
    t.Good s ((program M R t hd hk hg hv).run f) :=
  Orbit.correct (by omega) _ _ (orbit_correct M R t hd hk hg hv f) h
variable (f : Replies R r t) (hsmall : k ≤ d + s)

include hsmall in
theorem orbit_cost :
    let w := W r d e b (t.measure R)
    Orbit.Priced (orbitCalls M R t hd hk hg hv) f ⟨w ^ 24,w ^ 5,w ^ 13⟩ := by
  let w := W r d e b (t.measure R)
  have h := scale R t r d e b
  have ht := t.header R
  dsimp only
  intro i
  let n := (t.orbit R i).rows
  let T := t.hierarchy R i
  have hn : n ≤ t.rows := Forest.orbit_le R t i
  have hn' : n ≤ w := (show n ≤ t.measure R by omega).trans h.packet
  have hT := T.visits_le.trans (Nat.pow_le_pow_left hn' _)
  have he := Size.mul (Size.mul (Nat.pow_le_pow_left hn' 2)
    (Size.add h.two (Size.one h.packet) (Size.one h.one))) (Size.one h.operation)
  have hu := Size.add h.two (Size.up h.two he (by decide : 2 + (1 + 1) + 1 ≤ 23))
    (Size.mul hT (le_refl (w ^ 20)))
  have hi := hierarchy_cost M R t hd hk hg hn (orbit_fixed R t hv i) _ T f hsmall
    (Tree.compress_small R (t.orbit R i).cell)
  exact Charges.raise (Charges.charge _ hi) hu (Size.mul hT (le_refl (w ^ 2))) le_rfl

def outer (r : Rates) (e b : ℕ) := exponent r e b * 29

include hsmall in
theorem program_cost :
    let z := amount d (outer r e b) (t.measure R)
    Query.Within (fun q => q.val.measure R) f (program M R t hd hk hg hv) ⟨z,z,z⟩ := by
  let w := W r d e b (t.measure R)
  let N := t.measure R
  have h := scale R t r d e b
  have ht := t.header R
  have hn : t.rows ≤ w := (show t.rows ≤ t.measure R by omega).trans h.packet
  have he := Size.plus h.two (h.fee 16) (Size.plus h.two (le_refl (w ^ 24)) (h.fee 15))
  have hz := Size.plus h.two (Size.mul (Size.one h.packet) (Size.one h.operation))
    (Size.mul (Size.one hn) he)
  have hb := Size.mul ((t.build_bound R).trans (Nat.pow_le_pow_left h.packet _))
    (Size.one h.operation)
  have hcost : t.buildUnits R * N ^ r.operation +
      (N * N ^ r.operation + t.rows * (N ^ (16 + r.operation) + (w ^ 24 + N ^ (15 + r.operation))))
        ≤ w ^ 29 := Size.plus h.two hb hz
  have hc : t.rows * (w ^ 5 + 1) ≤ w ^ 7 :=
    Size.mul (Size.one hn) (Size.plus h.two le_rfl (Size.one h.one))
  have hw := Orbit.within (by omega : 1 ≤ k) _ f (orbit_cost M R t hd hk hg hv f hsmall)
  dsimp only [outer,amount]
  rw [Nat.pow_mul]
  exact Charges.raise (Charges.charge _ hw) hcost (Size.up h.two hc (by decide))
    (Size.up h.two (max_le le_rfl (Nat.pow_le_pow_left h.packet _)) (by decide))

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
