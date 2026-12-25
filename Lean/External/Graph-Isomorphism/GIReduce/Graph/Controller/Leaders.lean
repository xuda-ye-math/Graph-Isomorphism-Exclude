module

public import GIReduce.Graph.Controller.Statistics

@[expose] public section

/-!
# A distinguished minimum-peak vertex in each component

The original vertex label breaks ties. These indices are used only to
choose trial anchors. They need not be invariant under isomorphism.
-/

namespace GI.Graph.Search

variable {n : ℕ} {r : Rows n} {G : SimpleGraph (Fin n)}

def noLater (r : Rows n) (a b : Fin n) : Bool :=
  decide (score r a ≤ score r b) &&
    (!decide (score r b ≤ score r a) || decide (a.val ≤ b.val))

def acceptable (r : Rows n) (a b : Fin n) : Prop :=
  (!marks r a n b || noLater r a b) = true

instance (r : Rows n) (a : Fin n) : DecidablePred (acceptable r a) := by
  intro b
  unfold acceptable
  infer_instance

def leader (r : Rows n) (a : Fin n) : Bool := decide (∀ b, acceptable r a b)

def ranking (r : Rows n) (a : Fin n) := score r a * n + a.val

theorem noLater_iff (r : Rows n) (a b : Fin n) :
    noLater r a b = true ↔ ranking r a ≤ ranking r b := by
  have lt (x y : Fin n) (h : score r x < score r y) : ranking r x < ranking r y := by
    have e := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at e
    unfold ranking
    omega
  unfold noLater
  rw [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_false_iff_not]
  rcases Nat.lt_trichotomy (score r a) (score r b) with h|h|h
  · exact iff_of_true ⟨h.le,.inl (Nat.not_le_of_lt h)⟩ (lt a b h).le
  · simp [ranking,h]
  · exact iff_of_false (fun t => (Nat.not_le_of_lt h) t.1) (Nat.not_le_of_lt (lt b a h))

theorem leader_iff (hr : Presents r G) (a : Fin n) :
    leader r a = true ↔
      ∀ b, G.connectedComponentMk b = G.connectedComponentMk a → ranking r a ≤ ranking r b := by
  rw [leader,decide_eq_true_eq]
  simp only [acceptable, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, component_eq hr, noLater_iff, imp_iff_not_or]

theorem leader_min (hr : Presents r G) (c : G.ConnectedComponent) (a : c)
    (ha : leader r a.val = true) (x : c) : peak c.toSimpleGraph a ≤ peak c.toSimpleGraph x := by
  rw [← score_component hr c a,← score_component hr c x]
  have h := (leader_iff hr a).mp ha x (x.property.trans a.property.symm)
  exact (Bool.and_eq_true _ _ |>.mp ((noLater_iff r a x).mpr h)).1 |> of_decide_eq_true

theorem leader_exists (hr : Presents r G) (c : G.ConnectedComponent) :
    ∃ a : c, leader r a.val = true := by
  let := Fintype.ofFinite c
  let := c.connected_toSimpleGraph.nonempty
  obtain ⟨a, _, least⟩ := Finset.exists_min_image Finset.univ
    (fun x : c => ranking r x.val) Finset.univ_nonempty
  apply Exists.intro a
  apply (leader_iff hr a).mpr
  intro b h
  exact least ⟨b,h.trans a.property⟩ (Finset.mem_univ _)

theorem leader_unique (hr : Presents r G) {a b : Fin n}
    (ha : leader r a = true) (hb : leader r b = true)
    (eq : G.connectedComponentMk a = G.connectedComponentMk b) : a = b := by
  have ab := (noLater_iff r a b).mpr ((leader_iff hr a).mp ha b eq.symm)
  have ba := (noLater_iff r b a).mpr ((leader_iff hr b).mp hb a eq)
  simp [noLater] at ab ba
  exact Fin.ext (by omega)

/-- The successful entries of the finite mask enumerate components without repeats. -/
noncomputable def leadersEquiv (hr : Presents r G) :
    {x : Fin n // leader r x = true} ≃ G.ConnectedComponent := by
  refine Equiv.ofBijective (fun x => G.connectedComponentMk x.val) ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (leader_unique hr x.property y.property h)
  · intro c
    obtain ⟨a,ha⟩ := leader_exists hr c
    exact ⟨⟨a.val,ha⟩,a.property⟩

end GI.Graph.Search
