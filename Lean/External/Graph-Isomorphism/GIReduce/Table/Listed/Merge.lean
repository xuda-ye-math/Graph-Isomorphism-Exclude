module

public import GITheory.Table.Block.Listed
public import GIReduce.Table.Listed.Alternatives
public import GIReduce.Table.Block.Cost

@[expose] public section

/-!
# Merging a block whose permutation image has been listed

The image can be small even with many children. For each lifted image
element, solve the conjunction of its selected cell constraints and merge
the results. All requests in this branch have one block and no extra
permutation factor.
-/

namespace GI.Tables.Layer

open GI.Faithful

variable {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a : Fin m)
    (c : Fin n → Fin n → Answer G) (u : G)
    (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)

def selected (z : σ.stabilizer a) : List (Answer G) :=
  (p.children a).points.map fun x => c x (ρ.act x (z.val * u))

theorem selected_length (z : σ.stabilizer a) : (p.selected a c u z).length ≤ n := by
  rw [selected, List.length_map]
  exact p.count_le _

theorem selected_all (z : σ.stabilizer a) :
    Listed.all (p.selected a c u z) = p.branch a (entries c) u z := by
  ext g
  constructor
  · intro h i
    exact h _ (List.mem_map.mpr ⟨_, (p.children a).atRow_mem i, rfl⟩)
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    exact h i

theorem selected_compact (hc : SmallCells s c) (z : σ.stabilizer a) :
    ∀ y ∈ p.selected a c u z, Compact s y := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact hc _ _

def trial (z : σ.stabilizer a) : One.Dialogue r R t :=
  Listed.conjunction R r t hd (p.selected a c u z)

def listed (l : List (σ.stabilizer a)) : One.Dialogue r R t :=
  Listed.alternatives (p.trial R a c u r t hd) l

variable (f : ∀ q : r.Request R t, q.val.Reply) (l : List (σ.stabilizer a))

theorem listed_exact (hc : Compatible ρ (entries c)) (hl : Image.Covers (p.children a).action l)
    (h : Orbit.Valid f (p.listed R a c u r t hd l)) :
    Exact ((p.listed R a c u r t hd l).run f) (p.table (entries c) a (σ.act a u)) := by
  rw [← p.branches a _ u hc hl]
  apply Listed.alternatives_exact _ _ f _ (p.branches_closed a _ u hc hl) _ h
  intro z _ hz
  rw [← selected_all]
  exact Listed.conjunction_exact R r t hd f _ hz

theorem listed_compact : Compact s ((p.listed R a c u r t hd l).run f) :=
  Listed.alternatives_compact _ _ _

theorem listed_within (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (p.listed R a c u r t hd l)
      ⟨l.length * (s ^ 2 + 1) * t.measure R ^ r.operation +
        l.length * ((n + 1) * t.measure R ^ (15 + r.operation)),
        l.length * n, t.measure R ^ 13⟩ := by
  apply Listed.alternatives_within (b := ⟨(n+1) * t.measure R ^ (15 + r.operation),
    n, t.measure R ^ 13⟩)
  intro z _
  have he := p.selected_length a c u z
  exact Charges.raise
    (Listed.conjunction_within R r t hd f _ (p.selected_compact a c u hc z))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right he _)) he le_rfl

end GI.Tables.Layer
