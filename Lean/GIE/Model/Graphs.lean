module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! # Clique subdivisions as disjoint paths between distinct branch vertices -/

namespace GIE

abbrev Pair (h : ℕ) := {e : Fin h × Fin h // e.1 < e.2}

/-- Every unordered pair is oriented from the smaller branch label to the larger one.
Additional edges of the ambient graph do not enter the definition. -/
structure CliqueSubdivision {V : Type*} (G : SimpleGraph V) (h : ℕ) where
  branch : Fin h ↪ V
  path : ∀ e : Pair h, G.Walk (branch e.val.1) (branch e.val.2)
  simple : ∀ e, (path e).IsPath
  ends : ∀ e i, branch i ∈ (path e).support → i = e.val.1 ∨ i = e.val.2
  meet : ∀ e f, e ≠ f → ∀ x, x ∈ (path e).support → x ∈ (path f).support →
    ∃ i, branch i = x

def ExcludesCliqueSubdivision {V : Type*} (G : SimpleGraph V) (h : ℕ) : Prop :=
  ¬ Nonempty (CliqueSubdivision G h)

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {h : ℕ}

/-- Transport along any injective graph homomorphism, including subgraph inclusions. -/
def CliqueSubdivision.map (s : CliqueSubdivision G h) (f : G →g H)
    (hinj : Function.Injective f) : CliqueSubdivision H h where
  branch := s.branch.trans ⟨f, hinj⟩
  path e := (s.path e).map f
  simple e := (s.simple e).map hinj
  ends e i hi := by
    change f (s.branch i) ∈ ((s.path e).map f).support at hi
    rw [SimpleGraph.Walk.support_map] at hi
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp hi
    have eq : x = s.branch i := hinj ex
    exact s.ends e i (eq ▸ hx)
  meet e g hne x he hg := by
    change x ∈ ((s.path e).map f).support at he
    change x ∈ ((s.path g).map f).support at hg
    rw [SimpleGraph.Walk.support_map] at he hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨b,hb,eab⟩ := List.mem_map.mp hg
    obtain rfl := hinj eab
    obtain ⟨i,hi⟩ := s.meet e g hne _ ha hb
    exact ⟨i,congrArg f hi⟩

theorem ExcludesCliqueSubdivision.of_injective (hh : ExcludesCliqueSubdivision H h)
    (f : G →g H) (hinj : Function.Injective f) : ExcludesCliqueSubdivision G h :=
  fun ⟨s⟩ => hh ⟨s.map f hinj⟩

theorem ExcludesCliqueSubdivision.induce (hh : ExcludesCliqueSubdivision G h) (S : Set V) :
    ExcludesCliqueSubdivision (G.induce S) h :=
  hh.of_injective (SimpleGraph.Embedding.induce S).toHom Subtype.val_injective

theorem excludes_of_lt {n : ℕ} (G : SimpleGraph (Fin n)) (hn : n < h) :
    ExcludesCliqueSubdivision G h := by
  rintro ⟨s⟩
  have := Fintype.card_le_of_injective _ s.branch.injective
  simp only [Fintype.card_fin] at this
  exact hn.not_ge this

end GIE
