module

public import GIE.Vectors.Query

@[expose] public section

/-! # A strict decrease of the undetected subspace

The selected operator need not be idempotent. Its restriction to the
chosen minimal submodule need only be nonzero.
-/

noncomputable section
namespace GIE.Vectors.Query.Screen

open GI GI.FiniteAlgebra GI.RAM.Quartic GI.LogSquared.ModuleTest
open GI.LogSquared.Wide.Wire.LeafPlay

variable {q : Query} (r : q.Screen)

theorem simple (hs : Minimal q.N.action r.U) : r.frame.action.Simple := by
  intro W h
  change Submodule (ZMod q.p) r.U at W
  have le : W.map r.U.subtype ≤ r.U := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hs' : ∀ g, (W.map r.U.subtype).map (q.N.action.act g) ≤ W.map r.U.subtype := by
    rintro g _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,h g ⟨x,hx,rfl⟩,rfl⟩
  have inj := Submodule.map_injective_of_injective r.U.subtype_injective
  rcases hs.2.2 _ le hs' with a|a
  · exact Or.inl (inj (by erw [Submodule.map_bot,a]))
  · exact Or.inr (inj (by erw [Submodule.map_top,Submodule.range_subtype,a]))

variable (h : r.U ≠ ⊥)

def tests := q.N.coords.tests.map (fun c => c.comp (r.chosen h).cut)
def rest := kernelRows r.rows (Elimination.tests (r.tests h))

theorem remainder (v : q.N.V) :
    v ∈ rowSpan (ZMod q.p) (r.rest h) ↔ v ∈ r.U ∧ (r.chosen h).cut v = 0 := by
  have hl : ∀ f ∈ Elimination.tests (r.tests h), LinearOnSpace ⊤ f := by
    intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap _ _
  rw [rest,kernelRows_correct hl le_top]
  apply and_congr_right
  intro _
  constructor
  · intro e
    exact q.N.coords.separates _ fun c hc => e _ (List.mem_map.mpr
      ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,rfl⟩)
  · intro e f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hu
    exact (congrArg c e).trans (map_zero c)

def next : q.Screen where
  rows := r.rest h
  short := (kernelRows_length _ _).le.trans r.short
  stable := by
    apply stable_of_le
    rintro g _ ⟨x,hx,rfl⟩
    obtain ⟨hu,hx⟩ := (r.remainder h _).mp hx
    rw [r.remainder h,← (r.chosen h).commutes,hx,map_zero]
    exact ⟨(r.stable g).le ⟨x,hu,rfl⟩,rfl⟩

theorem drops : (r.next h).level < r.level := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (fun v hv => ((r.remainder h v).mp hv).1) ?_
  intro he
  obtain ⟨i,hi⟩ := (r.chosen h).detects
  have hx := (r.obtainRows h).choose_spec.2.2.2 (row_mem (List.get_mem _ i))
  exact hi ((r.remainder h _).mp (he hx)).2

def request : Simple where
  root := {
    d := q.d
    p := q.p
    s := q.s
    P := Fin q.s
    N := (r.focus h).frame
    act := q.act
    view := ⟨q.view.e,q.view.points,q.view.action⟩
    simple := (r.focus h).simple (r.focus_minimal h)
    positive := (r.focus h).frame.dimension_pos_iff.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr (r.focus_minimal h).1) }
  small := q.small
  degree := q.degree
  coprime := q.coprime
  source := ⟨_,(r.chosen h).into q.source⟩
  target := ⟨_,(r.chosen h).into q.target⟩

def delta (q : Query) (g : q.N.G) := q.N.action.act g q.source - q.target

theorem survives (g : q.N.G) :
    (r.request h).root.N.action.act g (r.request h).source = (r.request h).target ↔
      (r.chosen h).cut (delta q g) = 0 := by
  rw [delta,map_sub,sub_eq_zero,← (r.chosen h).commutes]
  exact Subtype.ext_iff

end GIE.Vectors.Query.Screen
