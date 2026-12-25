module

public import GIMachine.First.Lift.Map
public import GITheory.Table.Block.Least

@[expose] public section

/-!
# One layer of a deterministic block hierarchy

The only numerical input consists of the row degree and its ordered
permutation generators. The output gives the number of classes and
the exact zero-based parent of every row. No transitivity assumption
is needed to compute one layer.
-/

namespace GI.RAM.First.Least

open GraphIso GraphIso.Cost

abbrev Input := Ty.prod .nat Ty.gens
abbrev Output := Ty.prod .nat (.array .nat)
abbrev Pair := Ty.prod .nat .nat
abbrev Relation := Ty.list Pair
abbrev Check {t : Ty} (p : Code Ty.denote t) (z : t.denote) (c : ℕ) :=
  RunsWithin Ctx.empty (base.proc Ty.denote) p z c

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n)) (gs : List G)

def datum (g : G) : Ty.perm.denote := PermData.ofPerm (ρ.toPerm g)

def input : Input.denote := (n,gs.map (datum ρ))

def output (hg : listGroup gs = ⊤) (hn : 2 ≤ n) : Output.denote :=
  (Tables.BlockIndex.count (Tables.Least.relation ρ gs hn),
    Array.ofFn fun i => ((Tables.Least.layer ρ gs hg hn).parent i).val)

def size (n g : ℕ) := 16+n+g

structure Solver where
  entry : (var : Ty → Type) → var Input → Code var Output
  entry_wf : ∀ {v w : Ty → Type} (a : v Input) (b : w Input),
    Prog.Wf true [⟨Input,a,b⟩] (entry v a) (entry w b)
  k : ℕ
  run : ∀ {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n))
      (gs : List G) (hg : listGroup gs = ⊤) (hn : 2 ≤ n),
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (input ρ gs))
        (output ρ gs hg hn) tr ∧ tr.localCost ≤ (size n gs.length)^k

def pair (p : Fin n × Fin n) : Pair.denote := (p.1.val,p.2.val)

def square (n : ℕ) := (List.finRange n).product (List.finRange n)

def rows (R : Finset (Fin n × Fin n)) := (square n).filter fun xy => decide (xy ∈ R)

def present (R : Finset (Fin n × Fin n)) : Relation.denote := (rows R).map pair

theorem square_length (n : ℕ) : (square n).length = n*n := by
  exact (List.length_product (List.finRange n) (List.finRange n)).trans (by simp)

theorem mem_rows (R : Finset (Fin n × Fin n)) (p : Fin n × Fin n) :
    p ∈ rows R ↔ p ∈ R := by rcases p with ⟨a,b⟩; simp [rows,square]

theorem rows_length (R : Finset (Fin n × Fin n)) : (rows R).length = R.card := by
  have hn : (square n).Nodup :=
    (List.nodup_finRange n).product (List.nodup_finRange n)
  have he : (rows R).toFinset = R := by ext p; simp [mem_rows]
  exact ((List.toFinset_card_of_nodup (hn.filter _)).symm).trans (congrArg Finset.card he)

theorem rows_bound (R : Finset (Fin n × Fin n)) : (rows R).length ≤ n*n :=
  (List.length_filter_le _ _).trans (square_length n).le

theorem present_length (R : Finset (Fin n × Fin n)) : (present R).length = R.card :=
  (List.length_map _).trans (rows_length R)

theorem present_bound (R : Finset (Fin n × Fin n)) : (present R).length ≤ n*n :=
  (List.length_map _).le.trans (rows_bound R)

end GI.RAM.First.Least
