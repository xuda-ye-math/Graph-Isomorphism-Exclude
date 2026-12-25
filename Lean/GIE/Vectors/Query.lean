module

public import GIE.Vectors.Simple
public import GIE.Vectors.Select
public import Isomorphism.LogSquared.ModuleRAM.Program

@[expose] public section

/-! # The same prime-field problem throughout the projection sequence -/

noncomputable section
namespace GIE.Vectors

open GI GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.ModuleTest
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic

structure Query where
  d : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  s : ℕ
  N : Frame.{0,0} p (Fin s) d
  act : N.G →* Faithful.Perm s
  view : Affine.Descent.View N act
  degree : 5 ≤ d
  small : GammaHat d N.G
  coprime : Nat.Coprime p (Nat.card N.G)
  source : N.V
  target : N.V

attribute [instance] Query.prime

namespace Query

variable (q : Query)

def group : Acting q.N.G q.s q.d :=
  ⟨q.act,q.view.faithful,q.N.gens,q.N.generated,q.small,q.degree⟩

def solutions : Set q.N.G := {g | q.N.action.act g q.source = q.target}

structure Screen (q : Query) where
  rows : List q.N.V
  short : rows.length ≤ q.N.width
  stable : q.N.action.Stable (rowSpan (ZMod q.p) rows)

def initial : q.Screen where
  rows := q.N.coords.gens
  short := le_max_left _ _
  stable := by
    rw [q.N.coords.spans]
    exact stable_of_le _ (fun _ => le_top)

namespace Screen
variable {q} (r : q.Screen)

abbrev U := rowSpan (ZMod q.p) r.rows

def level := Module.finrank (ZMod q.p) r.U

def frame := q.N.change (q.N.action.subaction r.U r.stable) (q.N.coords.inside r.rows)
  (q.N.action.factors_subaction r.U r.stable)

theorem narrow : r.frame.width ≤ q.N.width := by
  change max (q.N.coords.inside r.rows).gens.length
    (q.N.coords.inside r.rows).tests.length ≤ _
  rw [(q.N.coords.cut_lengths r.rows).1,(q.N.coords.cut_lengths r.rows).2.2.1]
  exact max_le r.short (le_max_right _ _)

def restricted : Action where
  p := q.p
  G := q.N.G
  finite := Fintype.ofFinite _
  V := r.U
  gens := q.N.gens
  generated := q.N.generated
  linear := q.N.action.subaction r.U r.stable
  coords := q.N.coords.inside r.rows

def active (h : r.U ≠ ⊥) : Positive :=
  ⟨r.restricted,r.restricted.frame.dimension_pos_iff.mpr
    (Submodule.nontrivial_iff_ne_bot.mpr h)⟩

theorem obtainRows (h : r.U ≠ ⊥) :
    ∃ l : List q.N.V, (r.active h).result = Elimination.rows q.N.coords.tests l ∧
      l.length ≤ q.N.width ∧ Minimal q.N.action (rowSpan (ZMod q.p) l) ∧
      rowSpan (ZMod q.p) l ≤ r.U := by
  obtain ⟨rs,hw,hl,hm⟩ := (r.active h).succeeds _ le_rfl
  change List r.U at rs
  refine ⟨rs.map r.U.subtype,hw.trans (Affine.Change.inside_rows q.N.coords r.rows rs),
    ?_,?_⟩
  · rw [List.length_map]
    exact hl.trans r.narrow
  rw [Coordinates.rowSpan_image]
  exact ⟨lift_minimal q.N.action r.stable _ hm,fun _ ⟨x,_,e⟩ => e ▸ x.property⟩

def focus (h : r.U ≠ ⊥) : q.Screen where
  rows := (r.obtainRows h).choose
  short := (r.obtainRows h).choose_spec.2.1
  stable := stable_of_le _ (r.obtainRows h).choose_spec.2.2.1.2.1

theorem focus_minimal (h : r.U ≠ ⊥) : Minimal q.N.action (r.focus h).U :=
  (r.obtainRows h).choose_spec.2.2.1

theorem chosen (h : r.U ≠ ⊥) : Chosen q.N (r.focus h).rows :=
  ⟨q.coprime,(r.focus h).stable,(r.focus_minimal h).1⟩

end Screen
end Query
end GIE.Vectors
