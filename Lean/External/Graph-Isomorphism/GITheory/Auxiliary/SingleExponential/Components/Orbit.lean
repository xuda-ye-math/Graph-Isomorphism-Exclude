module

public import GITheory.Auxiliary.SingleExponential.Components.Local
public import GITheory.Auxiliary.SingleExponential.Components.Rank
public import GITheory.Auxiliary.SingleExponential.Components.Simple
public import GITheory.Table.Roster

@[expose] public section

/-!
# One table per orbit of rectangle indices

Rows are numbered by their first occurrences in a Schreier scan.
Each source stabilizer acts on the entire original letter domain. The
dimension estimate counts the disjoint rectangles inside the charged
space, independently of the size of that letter domain.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]

open GI.Tables Module

variable [Finite W] [DecidableEq W]

structure Orbit (P R : Family F G W) where
  list : Roster (motion P R)
  trans : ∀ i j, ∃ g, list.action.act i g = j

namespace Orbit

variable {P R : Family F G W}

def scan (P R : Family F G W) [Fintype (Address P R)] (l : List G) (hl : listGroup l = ⊤)
    (z : Address P R) : Orbit P R :=
  ⟨Roster.orbit (motion P R) l hl z,Roster.transitive _ _ _ _⟩

variable (o : Orbit P R)

abbrev count := o.list.points.length
abbrev Index := o.list.Index
abbrev addr := o.list.atRow
abbrev action := o.list.action
abbrev K (i : o.Index) := o.action.stabilizer i

def value (x : W) (i : o.Index) := cut P R (o.addr i) x

def table (x y : W) := (physical P R).table o.action (o.value x) (o.value y)

def joint (x y : W) := Matches o.action (o.table x y)

theorem carries (i : o.Index) (g : G) :
    (motion P R).act (o.addr i) g = o.addr (o.action.act i g) :=
  (o.list.equivariant _ _).symm

theorem fixed (i : o.Index) : o.K i ≤ (motion P R).stabilizer (o.addr i) :=
  fun g hg => (o.carries i g).trans (congrArg o.addr hg)

theorem compatible (x y : W) : Compatible o.action (o.table x y) :=
  (physical P R).compatible _ _ _

theorem keeps (x y : W) : solutions P R x y ⊆ o.joint x y :=
  fun _ h => individual h o.action o.addr o.carries

theorem full_iff (x y : W) (l : List G) (hl : listGroup l = ⊤) :
    o.joint x y = Set.univ ↔
      (∀ i, 1 ∈ solutions P R (o.value x i) (o.value y i)) ∧
      ∀ g ∈ l, ∀ i, g ∈ solutions P R (o.value x i) (o.value x (o.action.act i g)) :=
  (physical P R).full_iff _ _ _ _ hl

variable {V : Submodule F W} (h : Invariant P R V)

abbrev space (V : Submodule F W) (i : o.Index) := piece P R V (o.addr i)

include h in
theorem rank [Module.Finite F W] (i : o.Index) :
    o.count * finrank F (o.space V i) ≤ finrank F V := by
  have hm (j : o.Index) : ∃ g, (motion P R).act (o.addr i) g = o.addr j := by
    obtain ⟨g,hg⟩ := o.trans i j
    exact ⟨g,(o.carries i g).trans (congrArg o.addr hg)⟩
  have a := h.orbit_rank (o.addr i) o.addr o.list.injective hm
  rw [Fintype.card_fin] at a
  exact a

include h in
theorem zero {i : o.Index} [Module.Finite F W] (hz : finrank F (o.space V i) = 0)
    {x : W} (hx : x ∈ V) (j : o.Index) : o.value x j = 0 := by
  obtain ⟨g,hg⟩ := o.trans i j
  have e := (o.carries i g).trans (congrArg o.addr hg)
  have he : finrank F (o.space V j) = 0 := (h.rank_eq e).symm.trans hz
  have hm := h.cut_mem (o.addr j) hx
  have hbot : o.space V j = ⊥ := Submodule.finrank_eq_zero.mp he
  exact (show o.value x j ∈ (⊥ : Submodule F W) from hbot ▸ hm)

include h in
theorem zero_full [Module.Finite F W] {i : o.Index} (hz : finrank F (o.space V i) = 0)
    {x y : W} (hx : x ∈ V) (hy : y ∈ V) : o.joint x y = Set.univ := by
  refine Set.eq_univ_of_forall fun g j => ⟨rfl,P.lift g,R.lift g,P.base g,R.base g,?_⟩
  rw [o.zero h hz hx,o.zero h hz hy,zero_mul,mul_zero]

end Orbit
end GI.Auxiliary.SingleExponential.Components
