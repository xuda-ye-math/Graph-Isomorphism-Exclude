module

public import GITheory.Abelian.Types.Rectangle
public import GIReduce.Algebra.Finite.Transport.Result

@[expose] public section

/-!
# Recovering one skipped entry per row

The chosen row has a successful entry in column b. For another
row choose any success outside b. If the corresponding cell in
the first row is empty, the skipped cell must be empty. Otherwise
a single right shift recovers its entire coset.
-/

namespace GI.Abelian.Types.Sparse

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch

variable {G I : Type*} [Group G]

abbrev Cell (G : Type*) := Option (GeneratorCoset G)

abbrev Grid (G I : Type*) := I → I → Cell G

def pick (r : I → Cell G) : List I → Option (I × GeneratorCoset G)
  | [] => none
  | j :: js => match r j with
    | some u => some (j,u)
    | none => pick r js

omit [Group G] in
theorem picked {r : I → Cell G} {l : List I} {j : I} {u : GeneratorCoset G}
    (h : pick r l = some (j,u)) : j ∈ l ∧ r j = some u := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [pick] at h
    split at h
    next hi =>
      cases Option.some.inj h
      exact ⟨List.mem_cons_self,hi⟩
    next =>
      have ht := ih h
      exact ⟨List.mem_cons_of_mem i ht.1,ht.2⟩

omit [Group G] in
theorem absent {r : I → Cell G} {l : List I} (h : pick r l = none) :
    ∀ j ∈ l, r j = none := by
  induction l with
  | nil => exact fun _ hj => (List.not_mem_nil hj).elim
  | cons i l ih =>
    rw [pick] at h
    split at h
    next => contradiction
    next hi =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hi
      · exact ih h j hj

def rebuild (u : G) (bridge companion : Cell G) : Cell G :=
  bridge.bind fun v => Result.shift (MonoidHom.id _) (v.rep⁻¹ * u) companion

theorem rebuild_bound {m : ℕ} {u : G} {bridge companion : Cell G}
    (hc : ∀ c, companion = some c → c.generators.length ≤ m)
    {z : GeneratorCoset G} (hz : rebuild u bridge companion = some z) :
    z.generators.length ≤ m := by
  obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨c,hc',rfl⟩ := Option.map_eq_some_iff.mp hv
  rw [List.length_map]
  exact hc c hc'

theorem rebuild_eq {T : Table G I} (h : Rectangle T) {a b i j : I}
    {u : G} (hu : u ∈ T a b) {bridge : Cell G} (hb : answers bridge = T a j)
    {c : GeneratorCoset G} (hc : c.solutions = T i j) :
    answers (rebuild u bridge (some c)) = T i b := by
  cases bridge with
  | none =>
    exact (empty h hu ⟨c.rep,hc.le (mem_rightSet_self _ _)⟩ hb.symm).symm
  | some v =>
    have hv : v.rep ∈ T a j := hb.le (mem_rightSet_self _ _)
    exact (Result.shift_exact (MonoidHom.id G) (v.rep⁻¹ * u) (some c)).trans
      ((congrArg (Set.image (fun g => g * (v.rep⁻¹*u))) hc).trans (shift h hu hv))

end GI.Abelian.Types.Sparse
