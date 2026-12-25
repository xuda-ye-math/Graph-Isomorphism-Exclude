module

public import GIReduce.Bound.Ordinary.Elementary.Reply
public import GIReduce.Vector.Affine.Entries.Orbit
public import GIReduce.Vector.Affine.Translate

@[expose] public section

/-!
# Two bounded orbit tests before classification

Run a capped Schreier search from zero. A completed search gives a
full transporter in the original cover. If that search overflowed
but the search from the target succeeds, the fiber is empty. Only
equations with both affine orbits large can reach the next stage.
-/

namespace GI.Vector.Affine

open GI.Tables.Bounded GI.Sift

namespace Orbit

variable {G X : Type} [Group G] [Finite X] [DecidableEq X]
    (ρ : RightAction G X) (x : X) (s : List G) {c : ℕ} {R : List G}

theorem oversized (h : representatives ρ x s c = none) :
    c < Nat.card (Set.range (ρ.act x)) := by
  by_contra! hle
  obtain ⟨T,hT⟩ := representatives_complete (ρ := ρ) (x := x) (s := s) (cap := c)
    (fun m => by
      rw [← reached_card]
      exact (reached_bound ρ x s (fun t : Set.range (ρ.act x) => t.val)
        (fun g _ => ⟨⟨_,Set.mem_range_self g⟩,rfl⟩) m).trans hle)
  rw [h] at hT
  contradiction

omit [Finite X] in
theorem listed (hs : listGroup s = ⊤) (h : representatives ρ x s c = some R) :
    Nat.card (Set.range (ρ.act x)) ≤ c := by
  let f : Fin R.length → Set.range (ρ.act x) := fun i => ⟨_,Set.mem_range_self (R.get i)⟩
  have hf : Function.Surjective f := by
    rintro ⟨_,g,rfl⟩
    obtain ⟨r,hr,he⟩ := (representatives_valid h).2.complete g (by rw [hs]; exact Subgroup.mem_top _)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨i,Subtype.ext he⟩
  exact (Nat.card_le_card_of_surjective f hf).trans
    ((Nat.card_fin _).le.trans (representatives_valid h).1)

omit [Finite X] [DecidableEq X] in
theorem same (g : G) : Set.range (ρ.act (ρ.act x g)) = Set.range (ρ.act x) := by
  ext y
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨g*h,ρ.act_mul _ _ _⟩
  · rintro ⟨h,rfl⟩
    exact ⟨g⁻¹*h,by rw [← ρ.act_mul,mul_inv_cancel_left]⟩

end Orbit

namespace Job

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (x : Job N) (c : ℕ)

abbrev motion := N.action.affine x.f x.cocycle

omit [DecidableEq P] in
theorem motion_zero (g : N.G) : x.motion.act 0 g = x.f g := by
  change N.action.act g 0 + x.f g = _
  rw [map_zero,zero_add]

structure WideOrbit : Prop where
  source : c < Nat.card (Set.range x.f)
  target : c < Nat.card (Set.range (x.motion.act x.target))

def probe : x.Reply ⊕ PLift (x.WideOrbit c) := by
  let _ := N.coords.decEq
  have hz : x.motion.act 0 = x.f := funext x.motion_zero
  match h : representatives x.motion 0 N.gens c with
  | some R =>
    refine .inl (x.finish (Orbit.read x.motion 0 N.gens R x.target) ?_)
    rw [Orbit.read_exact _ _ _ _ _ N.generated (representatives_valid h).2,hz]
    rfl
  | none =>
    have ho := Orbit.oversized _ _ _ h
    match he : representatives x.motion x.target N.gens c with
    | some T =>
      refine .inl (x.finish none ?_)
      ext g
      change False ↔ x.f g = x.target
      refine iff_of_false id fun hg => ho.not_ge ?_
      have hl := Orbit.listed _ _ _ N.generated he
      rwa [← hg,← x.motion_zero g,Orbit.same] at hl
    | none =>
      exact .inr ⟨hz ▸ ho,Orbit.oversized _ _ _ he⟩

end Job
end GI.Vector.Affine
