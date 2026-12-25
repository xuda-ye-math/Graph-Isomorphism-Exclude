module

public import GITheory.Table.Roster
public import GIReduce.Table.One.PairCost

@[expose] public section

/-!
# Restriction of a table to one orbit

Every original orbit supplies a transitive subtable on its computed list
of points. Each restricted cell is an original cell. The size estimate
therefore uses the original input length uniformly over all orbits.
-/

namespace GI.Tables.Input

open GI.Faithful

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G) (t : Tables.Input G)

def restrict (p : Roster t.action) : Tables.Input G where
  rows := p.points.length
  action := p.action
  cell i j := t.cell (p.atRow i) (p.atRow j)
  compatible := p.compatible t.compatible

theorem restrict_iff (p : Roster t.action) (g : G) :
    g ∈ (t.restrict p).solutions ↔
      ∀ x ∈ p.points, g ∈ entries t.cell x (t.action.act x g) :=
  p.restrict_iff (entries t.cell) g

theorem restrict_size (p : Roster t.action) (hp : p.points.length ≤ t.rows) :
    (t.restrict p).measure R ≤ t.measure R ^ 14 := by
  have hn := t.min_measure R
  have ht := t.header R
  apply Size.packet _ hn
  · change s + 1 ≤ _
    omega
  · change p.points.length + 1 ≤ _
    omega
  · simpa only [packet, List.length_map] using t.gens_le R
  intro i j c hc
  change (t.cell (p.atRow i) (p.atRow j)).map (GeneratorCoset.project R.action) = some c at hc
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hc
  change (z.generators.map R.action).length ≤ _
  rw [List.length_map]
  exact Size.up (by omega) (Size.one (t.cell_length R _ _ z hz)) (by decide)

def orbit (i : Fin t.rows) := t.restrict (Roster.orbit t.action R.gens R.generated i)

theorem orbit_size (i : Fin t.rows) :
    (t.orbit R i).measure R ≤ t.measure R ^ 14 := by
  apply t.restrict_size R
  simpa only [Fintype.card_fin] using Roster.orbit_size t.action R.gens R.generated i

def Transitive := ∀ i j, ∃ g, t.action.act i g = j

theorem orbit_transitive (i : Fin t.rows) : (t.orbit R i).Transitive :=
  Roster.transitive _ _ _ _

theorem orbit_rows (i : Fin t.rows) :
    (t.orbit R i).rows = (Fibers.points R t.action i).card := by
  rw [Fibers.points, Sift.reached_card]
  change ((Sift.orbitReps _ _ _).map _).length = _
  rw [List.length_map, Sift.orbitReps]

theorem orbit_iff (i : Fin t.rows) (g : G) :
    g ∈ (t.orbit R i).solutions ↔
      ∀ x, (∃ h, t.action.act i h = x) → g ∈ entries t.cell x (t.action.act x g) := by
  rw [orbit, restrict_iff]
  exact forall_congr' fun x =>
    imp_congr_left (Roster.image_iff t.action R.gens R.generated i x)

theorem all_orbits (g : G) : (∀ i, g ∈ (t.orbit R i).solutions) ↔ g ∈ t.solutions :=
  ⟨fun h i => (t.orbit_iff R i g).mp (h i) i ⟨1, t.action.act_one _⟩,
   fun h i => (t.orbit_iff R i g).mpr (fun x _ => h x)⟩

end GI.Tables.Input
