module

public import GIReduce.Bound.Window.Interface

@[expose] public section

/-!
# Encoding coset intersection by one binary relation

Act with the two input groups on the two coordinates of the square.
The diagonal is the marked set. Its stabilizer consists exactly of
pairs of equal permutations. Invert the representative when entering
the left-coset string solver.
-/

namespace GI.Faithful.Window

variable {d : ℕ} (x : Input d)

abbrev Pair := x.cover.group × x.cover.group

def source : GeneratorCoset (Pair x) :=
  ⟨productGenerators x.left.generators x.right.generators,(x.left.rep,x.right.rep)⟩

theorem source_iff (g : Pair x) :
    g ∈ (source x).solutions ↔ g.1 ∈ x.left.solutions ∧ g.2 ∈ x.right.solutions := by
  rw [source,GeneratorCoset.solutions,listGroup_product]
  rfl

theorem source_length : (source x).generators.length ≤ 2 * (x.degree * x.degree) := by
  rw [source,productGenerators,List.length_append,List.length_map,List.length_map,two_mul,← sq]
  exact Nat.add_le_add x.compact.2.2.1 x.compact.2.2.2

def onProduct : Pair x →* Equiv.Perm (Fin x.degree × Fin x.degree) where
  toFun g := Equiv.prodCongr g.1.val g.2.val
  map_one' := rfl
  map_mul' _ _ := rfl

def action : Pair x →* Perm (x.degree*x.degree) :=
  finProdFinEquiv.permCongrHom.toMonoidHom.comp (onProduct x)

theorem action_pair (g : Pair x) (i j : Fin x.degree) :
    action x g (finProdFinEquiv (i,j)) = finProdFinEquiv (g.1.val i,g.2.val j) := by
  change (finProdFinEquiv.permCongr (onProduct x g)) _ = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

def diagonal {n : ℕ} (i : Fin (n*n)) : Bool :=
  decide ((finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2)

theorem diagonal_pair {n : ℕ} (i j : Fin n) :
    diagonal (finProdFinEquiv (i,j)) = decide (i = j) := by simp [diagonal]

abbrev task : Task where
  n := x.degree*x.degree
  gens := (source x).generators.map (action x)
  shift := (action x (source x).rep)⁻¹
  mark := diagonal

theorem matches_iff (g : Pair x) : (task x).Matches (action x g) ↔ g.1 = g.2 := by
  constructor
  · intro h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hh := h (finProdFinEquiv (i,i))
    change diagonal _ = diagonal (action x g _) at hh
    rwa [action_pair,diagonal_pair,diagonal_pair,decide_eq_true rfl,eq_comm,decide_eq_true_eq]
      at hh
  intro h z
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
  change diagonal _ = diagonal (action x g _)
  rw [action_pair,diagonal_pair,diagonal_pair,h]
  simp

theorem target {r : (task x).Reply} (hr : (task x).Valid r) (u : Perm (x.degree*x.degree)) :
    u ∈ (GeneratorCoset.interpret r).solutions ↔
      u ∈ (action x) '' (source x).solutions ∧ (task x).Matches u := by
  rw [Task.to_right _ hr,← GeneratorCoset.project_correct]
  change u ∈ RightSet _ (action x (source x).rep)⁻¹⁻¹ ∧ _ ↔ _
  rw [inv_inv]
  rfl

end GI.Faithful.Window
