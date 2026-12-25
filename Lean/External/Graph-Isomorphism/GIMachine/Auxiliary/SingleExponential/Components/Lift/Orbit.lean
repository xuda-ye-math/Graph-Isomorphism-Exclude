module

public import GIMachine.Quartic.Solvable.Evaluate.Chain
public import GITheory.Bound.Layers.Lift

@[expose] public section

/-!
# Schreier lists with nonunique lifts

The action is faithful only on the projected group. At each pruning
or compression step, retain the first available lift over each surviving
label. This permits repeated labels with different matrices. It also
keeps the projected traversal identical to the original one.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components.Lift

open Formula First First.Atom First.Image First.Labels Quartic Quartic.Aligned.Common

structure Model where
  v : View
  E : Type
  [group : Group E]
  down : E →* v.G
  tag : E → Bits
  cap : ℕ
  bound : ∀ t, (tag t).length ≤ cap

attribute [instance] Model.group

namespace Model

variable (M : Model) (s t : List M.E)

abbrev project := s.map M.down

def search (g : M.v.G) := s.find? (fun e => decide (M.down e = g))
def pick (g : M.v.G) := (M.search s g).getD 1

theorem hit {g : M.v.G} (hg : g ∈ M.project s) : M.search s g = some (M.pick s g) := by
  unfold pick
  cases he : M.search s g with
  | some => rfl
  | none =>
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp hg
    exact False.elim (List.find?_eq_none.mp he _ h (decide_eq_true rfl))

theorem pick_eq {g : M.v.G} (hg : g ∈ M.project s) : M.down (M.pick s g) = g :=
  of_decide_eq_true (List.find?_some (p := fun t => decide (M.down t = g)) (M.hit s hg))

def select (l : List M.v.G) := l.map (M.pick s)

theorem selected {l : List M.v.G} (h : l ⊆ M.project s) : M.project (M.select s l) = l := by
  rw [project,select,List.map_map]
  exact (List.map_congr_left (fun _ hx => M.pick_eq s (h hx))).trans (List.map_id _)

variable (x : M.v.X)

def prune := M.select s (Sift.prune M.v.D.ρ x (M.project s))

theorem pruned : M.project (M.prune s x) = Sift.prune M.v.D.ρ x (M.project s) :=
  M.selected _ (Sift.prune_sublist _ _ _).subset

def stages : ℕ → List M.E
  | 0 => [1]
  | n+1 => M.prune (Sift.expand s (stages n)) x

theorem stage (n : ℕ) : M.project (M.stages s x n) = Sift.stages M.v.D.ρ x (M.project s) n := by
  induction n with
  | zero => simp only [stages,project,List.map_cons,List.map_nil,map_one,Sift.stages]
  | succ n ih =>
    rw [stages,M.pruned,Sift.stages]
    exact congrArg (Sift.prune M.v.D.ρ x)
      ((Sift.expand_map M.down (M.stages s x n) s).trans (congrArg (Sift.expand (M.project s)) ih))

abbrev orbit := M.stages s x (Fintype.card M.v.X)

theorem orbit_eq : M.project (M.orbit s x) = Sift.orbitReps M.v.D.ρ x (M.project s) :=
  M.stage s x _

theorem one : 1 ∈ M.project (M.orbit s x) := by
  rw [M.orbit_eq]
  exact Sift.orbitReps_one _ _ _

def rep (g : M.v.G) := M.pick s (Sift.representative M.v.D.ρ x (M.project s) g)

theorem rep_eq (hs : 1 ∈ M.project s) (g : M.v.G) :
    M.down (M.rep s x g) = Sift.representative M.v.D.ρ x (M.project s) g :=
  M.pick_eq s (Sift.representative_mem _ _ hs _)

def residual (e : M.E) := e * (M.rep s x (M.down e))⁻¹

theorem residual_eq (hs : 1 ∈ M.project s) (e : M.E) :
    M.down (M.residual s x e) = Sift.residual M.v.D.ρ x (M.project s) (M.down e) := by
  rw [residual,map_mul,map_inv,M.rep_eq s x hs,Sift.residual]

def corrections :=
  t.flatMap fun r => (Sift.letters s).map fun a => M.residual t x (r*a)

theorem corrections_eq (ht : 1 ∈ M.project t) :
    M.project (M.corrections s t x) =
      Sift.schreierList M.v.D.ρ x (M.project s) (M.project t) := by
  rw [project,corrections,Sift.schreierList,project,project,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro r _
  simp only [← Sift.letters_map,List.map_map,Function.comp_def,M.residual_eq t x ht,map_mul]

def stabilizer := M.corrections s (M.orbit s x) x

theorem stabilizer_eq :
    M.project (M.stabilizer s x) = Sift.stabilizerList M.v.D.ρ x (M.project s) := by
  rw [stabilizer,M.corrections_eq s _ x (M.one s x),M.orbit_eq,Sift.stabilizerList]

def fix := M.select (M.stabilizer s x) (M.v.D.fix x (M.project s))

theorem fix_eq : M.project (M.fix s x) = M.v.D.fix x (M.project s) := by
  apply M.selected
  rw [M.stabilizer_eq]
  exact (compressWith_sublist M.v.D.member _).subset

end Model
end GI.RAM.Auxiliary.SingleExponential.Components.Lift
