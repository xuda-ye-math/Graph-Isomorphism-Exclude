module

public import GIReduce.Table.Fixed.Prefix.Price
public import GITheory.Table.Roster

@[expose] public section

/-!
# Applying an upper solver one row orbit at a time

Each orbit inherits the full kernel of the row action. A point is
specified for each transitive problem. The final conjunction includes
every orbit, with repetition allowed, and keeps exactly the elements
solving the original table. The empty table is allowed as well.
-/

namespace GI.Tables.Fixed

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} {K : Subgroup H}

abbrev OrbitSolver (R : Numbered d s G) (r : Rates) (t : Tables.Input G) (K : Subgroup H) :=
  {n : ℕ} → (ρ : RightAction H (Fin n)) → K ≤ ρ.toPerm.ker → Fin n → Cells H n →
    Cmd R r t (Answer H)

namespace OrbitSolver

variable (S : Scope R H) (t : Tables.Input G) (hd : 1 ≤ d) (A : OrbitSolver R r t K)
    (ρ : RightAction H (Fin n)) (hk : K ≤ ρ.toPerm.ker) (c : Cells H n) (i : Fin n)

def roster := Roster.orbit ρ S.base.gens S.base.generated i

theorem count : (roster S ρ i).points.length ≤ n := by
  simpa only [roster,Fintype.card_fin] using Roster.orbit_size ρ S.base.gens S.base.generated i

theorem center : i ∈ (roster S ρ i).points := Roster.center _ _ _ _

def first : (roster S ρ i).Index :=
  ⟨0, List.length_pos_of_mem (center S ρ i)⟩

include hk in
theorem kernel : K ≤ (roster S ρ i).action.toPerm.ker := by
  intro g hg
  apply ((roster S ρ i).action.ker_iff_fixed _).mpr
  intro j
  apply (roster S ρ i).injective
  rw [Roster.equivariant]
  exact (ρ.ker_iff_fixed g).mp (hk hg) _

def one : Cmd R r t (Answer H) :=
  let p := roster S ρ i
  A p.action (kernel S ρ hk i) (first S ρ i) (fun a b => c (p.atRow a) (p.atRow b))

def fill := Collect.fill none (one S t A ρ hk c) (List.finRange n)

def setup (n s : ℕ) := n * (n + 1) ^ 2 * (s ^ 2 + 1)

def all : Solver R r t K :=
  fun {n} ρ hk c => .charge (setup n s * t.measure R ^ r.operation)
    ((fill S t A ρ hk c).bind (fun a => S.impose r t hd (List.ofFn a)))

variable (f : Replies R r t)

def SoundOnOrbits :=
  ∀ {m : ℕ} (τ : RightAction H (Fin m)) (h : K ≤ τ.toPerm.ker) (a : Fin m) (z : Cells H m),
    (∀ j, ∃ g, τ.act a g = j) → Compatible τ (entries z) → Valid f (A τ h a z) →
      Exact ((A τ h a z).run f) (Matches τ (entries z))

def Short :=
  ∀ {m : ℕ} (τ : RightAction H (Fin m)) (h : K ≤ τ.toPerm.ker) (a : Fin m) (z : Cells H m),
    Compact s ((A τ h a z).run f)

theorem at_index :
    (fill S t A ρ hk c).run f i = (one S t A ρ hk c i).run f :=
  Collect.at_index _ _ _ _ (List.mem_finRange _)

theorem exact_one (h : SoundOnOrbits t A f) (hc : Compatible ρ (entries c))
    (hv : Valid f (fill S t A ρ hk c)) :
    Exact ((fill S t A ρ hk c).run f i)
      (Matches (roster S ρ i).action ((roster S ρ i).restrict (entries c))) := by
  rw [at_index]
  apply h _ _ _ _ (Roster.transitive _ _ _ _ _) ((roster S ρ i).compatible hc)
  rw [Valid,fill,Collect.requests] at hv
  exact fun q hq => hv q (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hq⟩)

theorem sound (h : SoundOnOrbits t A f) : Sound t f (all S t hd A) := by
  intro n ρ hk c hc hv
  dsimp only [all] at hv ⊢
  rw [Valid,Query.requests] at hv
  have hv' := (valid_bind f (fill S t A ρ hk c) (fun a => S.impose r t hd (List.ofFn a))).mp hv
  rw [Query.run, Query.run_bind]
  apply Eq.trans (S.impose_exact _ _ _ _ _ hv'.2)
  let a := (fill S t A ρ hk c).run f
  have he (i : Fin n) (g : H) :
      g ∈ (GeneratorCoset.interpret (a i)).solutions ↔
        ∀ y ∈ (roster S ρ i).points, g ∈ entries c y (ρ.act y g) := by
    rw [show (GeneratorCoset.interpret (a i)).solutions = _ from
      exact_one S t A ρ hk c i f h hc hv'.1]
    exact (roster S ρ i).restrict_iff _ _
  ext g
  constructor
  · intro h i
    exact (he i g).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) i (center S ρ i)
  · intro h z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (he i g).mpr fun y _ => h y

theorem compressed : Compressed t f (all S t hd A) := by
  intro n ρ hk c
  dsimp only [all]
  rw [Query.run,Query.run_bind]
  exact S.impose_compact _ _ _ _ _

end OrbitSolver
end GI.Tables.Fixed
