module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Grid
public import GIReduce.Table.Quartic.Ordinary

@[expose] public section

/-!
# Solvable series on a general permutation cover

The series belongs to the primitive image. Its factors are lifted
to the presenting group with the entire kernel. At every level the
conjunctions are still computed in the original request coordinates.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.ChiefStep GI.Tables.Fixed.Quartic

variable {G H : Type} [Group G] [Group H] {d s k l : ℕ}
    {x : ImageTask d l} {R : Numbered k s G} {r : Rates}
    (D : Projection k s x.b H x.P) (S : Scope R H) (t : Tables.Input G) (hk : 1 ≤ k)

abbrev At (R : Numbered k s G) (r : Rates) (t : Tables.Input G) (B : Node x) :=
  Solver R r t (B.group.comap D.project)

def lower : {B U : Node x} → Prefix B U → Group.IsSolvable U.group →
    At D R r t U → At D R r t B
  | B, U, .one h, hu, next => fun ρ _ c =>
    let A := D.factor (B.factor U h)
    letI := A.membership S
    letI := (Pull.abelian D.project D.onto).mpr (B.chief_abelian U h hu)
    let p := A.orbits ρ
    let L := A.lifts S
    let visit := fun a u => p.abelian S r t hk L a c u (next L.action L.kernel)
    .charge (Factor.setup (t.measure R) * t.measure R ^ r.operation)
      ((p.advance S visit).bind (next p.action p.kernel))
  | _, _, .join low high, hu, next =>
    lower low (Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective high.strict.le))
      (lower high hu next)

variable {B U : Node x} (T : Prefix B U) (hu : Group.IsSolvable U.group)
    (next : At D R r t U) (f : Replies R r t)

theorem lower_sound (hs : Fixed.Sound t f next) :
    Fixed.Sound t f (lower D S t hk T hu next) := by
  induction T with
  | @one B U h =>
    let M : Merge r k := ⟨by
      intro G H _ _ s n R S t B U _ _ A hn ρ hb a u c
      exact (Job.ofFactor A hn ρ hb a u c).listing S t hk r⟩
    have hm : M.Correct := by
      intro G H _ _ s n R S t B U _ _ A hn ρ hb a u c f hc h
      exact (Job.ofFactor A hn ρ hb a u c).listing_exact S t hk f hc h
    have hb := (Pull.abelian D.project D.onto).mpr (B.chief_abelian U h hu)
    intro n ρ hρ c hc hv
    have he := (D.factor (B.factor U h)).stage_sound S t hk M f next hm hs ρ hρ c hc
    simp only [Factor.stage] at he
    unfold Factor.visit at he
    simp only [dite_eq_left hb] at he
    dsimp only [lower] at hv ⊢
    exact he hv
  | join low high il ih =>
    intro n ρ h c
    dsimp only [lower]
    exact il _ _ (ih _ _ hs) ρ h c

theorem lower_compact (hs : Compressed t f next) :
    Compressed t f (lower D S t hk T hu next) := by
  induction T with
  | one h =>
    intro n ρ hb c
    dsimp only [lower]
    rw [Query.run,Query.run_bind]
    exact hs _ _ _
  | join low high il ih =>
    intro n ρ h c
    dsimp only [lower]
    exact il _ _ (ih _ _ hs) ρ h c

theorem lower_ordinary (hn : OnlyPairs.forRows next) :
    OnlyPairs.forRows (lower D S t hk T hu next) := by
  induction T with
  | one h =>
    intro n ρ hb c
    dsimp only [lower]
    refine OnlyPairs.charge (OnlyPairs.bind ?_ fun grid => hn _ _ grid)
    refine OnlyPairs.matrix fun i j => ?_
    unfold OrbitLayer.align
    apply OnlyPairs.charge
    split
    · exact OnlyPairs.done _
    refine OnlyPairs.gather fun l => ?_
    unfold OrbitLayer.trial
    exact OnlyPairs.bind (OnlyPairs.charge (OnlyPairs.matrix fun _ _ =>
      OnlyPairs.impose _ _ _ _ _)) fun grid =>
      OnlyPairs.bind (hn _ _ grid) fun _ => OnlyPairs.done _
  | join low high il ih =>
    intro n ρ hb c
    dsimp only [lower]
    exact il _ _ (ih _ _ hn) _ _ c

end GI.Vector.Homogeneous.Terminal.Row
