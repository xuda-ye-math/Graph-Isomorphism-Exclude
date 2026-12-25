module

public import GITheory.Group.Sift.Orbit
public import GITheory.Table.Closure

@[expose] public section

/-!
# Explicit numbering of an invariant set

The list order serves as a numbering. Lookup uses linear search on the
original points. For an orbit the Schreier search already supplies a list
with distinct images, so no choice of an equivalence is needed.
-/

namespace GI.Tables

variable {G X : Type} [Group G] {ρ : RightAction G X}

structure Roster (ρ : RightAction G X) where
  points : List X
  distinct : points.Nodup
  closed : ∀ x ∈ points, ∀ g, ρ.act x g ∈ points

namespace Roster

variable (p : Roster ρ)

abbrev Index := Fin p.points.length

def atRow : p.Index → X := p.points.get

theorem injective : Function.Injective p.atRow := fun _ _ e => p.distinct.get_inj_iff.mp e

theorem atRow_mem (i : p.Index) : p.atRow i ∈ p.points := List.get_mem _ _

variable [DecidableEq X]

def move (i : p.Index) (g : G) : p.Index :=
  ⟨p.points.idxOf (ρ.act (p.atRow i) g),
    List.idxOf_lt_length_iff.mpr (p.closed _ (p.atRow_mem i) g)⟩

theorem at_move (i : p.Index) (g : G) : p.atRow (p.move i g) = ρ.act (p.atRow i) g :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (p.closed _ (p.atRow_mem i) g))

def action : RightAction G p.Index where
  act := p.move
  act_one i := by
    apply p.injective
    rw [at_move, RightAction.act_one]
  act_mul i g h := by
    apply p.injective
    rw [at_move, at_move, at_move, RightAction.act_mul]

theorem equivariant (i : p.Index) (g : G) : p.atRow (p.action.act i g) = ρ.act (p.atRow i) g :=
  p.at_move _ _

def restrict (T : Table G X) : Table G p.Index := fun i j => T (p.atRow i) (p.atRow j)

theorem compatible {T : Table G X} (h : Compatible ρ T) :
    Compatible p.action (p.restrict T) where
  moves i _ g hg := p.injective ((p.equivariant i g).trans (h.moves hg))
  ternary _ _ _ _ _ _ _ hx hy hz := h.ternary hx hy hz

theorem restrict_iff (T : Table G X) (g : G) :
    g ∈ Matches p.action (p.restrict T) ↔ ∀ x ∈ p.points, g ∈ T x (ρ.act x g) := by
  constructor
  · intro h x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    rw [← show p.atRow _ = ρ.act (p.points.get i) g from p.equivariant i g]
    exact h i
  · intro h i
    rw [restrict, p.equivariant]
    exact h _ (p.atRow_mem i)

variable [Fintype X] (ρ : RightAction G X) (gens : List G) (hg : listGroup gens = ⊤) (x : X)

include hg in
theorem image_iff (y : X) :
    y ∈ (Sift.orbitReps ρ x gens).map (ρ.act x) ↔ ∃ g, ρ.act x g = y := by
  rw [List.mem_map]
  refine ⟨fun ⟨g, _, h⟩ => ⟨g, h⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact Sift.orbitReps_complete ρ x gens (hg.symm ▸ Subgroup.mem_top _)

def orbit : Roster ρ where
  points := (Sift.orbitReps ρ x gens).map (ρ.act x)
  distinct := Sift.stages_nodup _ _ _ _
  closed := by
    intro y hy g
    obtain ⟨u, rfl⟩ := (image_iff ρ gens hg x y).mp hy
    exact (image_iff ρ gens hg x _).mpr ⟨u * g, ρ.act_mul _ _ _⟩

theorem center : x ∈ (orbit ρ gens hg x).points :=
  (image_iff ρ gens hg x _).mpr ⟨1, ρ.act_one _⟩

theorem orbit_size : (orbit ρ gens hg x).points.length ≤ Fintype.card X := by
  rw [orbit, List.length_map]
  exact Sift.orbitReps_length _ _ _

theorem transitive (i j : (orbit ρ gens hg x).Index) :
    ∃ g, (orbit ρ gens hg x).action.act i g = j := by
  let p := orbit ρ gens hg x
  obtain ⟨u, hu⟩ := (image_iff ρ gens hg x _).mp (p.atRow_mem i)
  obtain ⟨v, hv⟩ := (image_iff ρ gens hg x _).mp (p.atRow_mem j)
  refine ⟨u⁻¹ * v, p.injective ?_⟩
  change p.atRow (p.action.act i _) = p.atRow j
  rw [p.equivariant, ← hu, ρ.act_mul, ρ.act_inv, hv]

end Roster

end GI.Tables
