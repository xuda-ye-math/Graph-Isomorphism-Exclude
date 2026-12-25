module

public import GIReduce.Table.Subset.Restrict
public import GITheory.Table.Roster

@[expose] public section

/-!
# Solving tables on numbered invariant subfamilies

The order of the input list fixes the row numbering. Index lookup needs only
equality on the original positions. Neither renumbering nor padding adds a
request to the intersection service.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X Y : Type} [Group G] {ρ : RightAction G X} {σ : RightAction G Y}

def Solver.descend (S : Solver ρ) (p : X → Y) (hp : Function.Surjective p)
    (he : ∀ i g, p (ρ.act i g) = σ.act (p i) g) : Solver σ where
  run c := S.run fun i j => c (p i) (p j)
  bound := S.bound
  exact c hc f := by
    rw [S.exact (fun i j => c (p i) (p j)) (fun _ _ _ _ _ _ _ a b d => hc a b d)]
    ext g
    constructor
    · intro h i
      obtain ⟨j,rfl⟩ := hp i
      rw [← he]
      exact h j
    · intro h i
      change g ∈ meaning c (p i) (p (ρ.act i g))
      rw [he]
      exact h _
  count c f := S.count _ _
  short c f := S.short _ _

variable [DecidableEq X] (p : Roster ρ)

abbrev Listed := {i // i ∈ p.points}

def listed : RightAction G (Listed p) where
  act i g := ⟨ρ.act i.val g,p.closed _ i.property _⟩
  act_one i := Subtype.ext (ρ.act_one i.val)
  act_mul i g h := Subtype.ext (ρ.act_mul i.val g h)

def locate (i : Listed p) : p.Index := ⟨p.points.idxOf i.val,List.idxOf_lt_length_iff.mpr i.property⟩

theorem locate_at (i : Listed p) : p.atRow (locate p i) = i.val :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr i.property)

theorem locate_surj : Function.Surjective (locate p) :=
  fun i => ⟨⟨_,p.atRow_mem i⟩,p.injective (locate_at p _)⟩

theorem locate_act (i : Listed p) (g : G) :
    locate p ((listed p).act i g) = p.action.act (locate p i) g := by
  apply p.injective
  rw [locate_at,p.equivariant,locate_at]
  rfl

def Solver.roster (S : Solver ρ) (s : List G) (hs : listGroup s = ⊤) : Solver p.action :=
  (S.restrict s (· ∈ p.points) (listed p) (fun _ _ => rfl) hs).descend
    (locate p) (locate_surj p) (locate_act p)

theorem Solver.roster_bound (S : Solver ρ) (s : List G) (hs : listGroup s = ⊤) :
    (S.roster p s hs).bound = S.bound := rfl

end GI.Tables.Subset
