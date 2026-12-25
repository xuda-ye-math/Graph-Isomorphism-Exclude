module

public import GIMachine.Auxiliary.SingleExponential.Merge
public import GIMachine.Quartic.Affine.Nonunit.Visible
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Order

@[expose] public section

/-!
# Visible inputs of the prime-field span solver

The degree used for the exponential budget is the cardinality of the
faithful letter set. An additional ambient numbering is retained for
the physical input and output. Only the two ordered generator tables
need to be translated between the numberings.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Position.Equalizer GI.FiniteAlgebra MulOpposite

namespace Job

variable (j : Job)

abbrev degree := Fintype.card j.X
abbrev numberedAction : j.G →* Perm j.degree :=
  (Ordered.number j.q.letters).permCongrHom.toMonoidHom.comp j.q.action
abbrev columns := (Coordinates.fromBasis j.q.b).tests
abbrev row (v : j.V) := Elimination.row j.columns v
abbrev rows (l : List j.V) := Elimination.rows j.columns l
abbrev coefficient (i : Fin j.q.m) (r : Fin j.q.n) := op (j.q.a i) • j.q.b r
abbrev action (g : j.G) (r : Fin j.q.n) := j.q.D.action.act g (j.q.b r)

theorem numbered_faithful : Function.Injective j.numberedAction :=
  (Ordered.number j.q.letters).permCongrHom.injective.comp j.q.faithful

end Job

variable {α : Type} {Γ : Context α} {x : α → Job}

structure Access (Γ : Context α) (x : α → Job) : Prop where
  size : Num Γ (fun i => (x i).n)
  degree : Num Γ (fun i => (x i).degree)
  budget : ∃ b : α → ℕ, Num Γ b ∧ ∀ i, 2 ^ (x i).degree ≤ b i
  generators : PermList Γ (fun i => (x i).q.gens.map (x i).u)
  letters : PermList Γ (fun i => (x i).q.gens.map (x i).numberedAction)
  algebra : Nonunit.Visible Γ (fun i => (x i).a)
  dimension : Num Γ (fun i => (x i).q.n)
  source : Word Γ (fun i => (x i).rows (x i).q.source)
  target : Word Γ (fun i => (x i).rows (x i).q.target)
  coeffAt : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ (r : ∀ i, Fin (x (e i)).q.m) (s : ∀ i, Fin (x (e i)).q.n),
      Num Δ (fun i => (r i).val) → Num Δ (fun i => (s i).val) →
        Word Δ (fun i => (x (e i)).row ((x (e i)).coefficient (r i) (s i)))
  actionAt : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ (g : ∀ i, (x (e i)).G) (s : ∀ i, Fin (x (e i)).q.n),
      Scan.Table Δ (fun i => (x (e i)).u (g i)) → Num Δ (fun i => (s i).val) →
        Word Δ (fun i => (x (e i)).row ((x (e i)).action (g i) (s i)))

abbrev Solver := ∀ p : ℕ, [Fact p.Prime] → GI.Auxiliary.Solver.{0,0} (ZMod p)

namespace Job

abbrev call (j : Job) (aux : Solver) := aux j.p j.q

end Job

def Physical (aux : Solver) : Prop :=
  ∀ {α : Type} {Γ : Context α} {x : α → Job}, Access Γ x →
    Word Γ (fun i => (x i).front ((x i).call aux))

namespace Access

variable (h : Access Γ x)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Access Δ (x ∘ e) := by
  obtain ⟨b,hb,le⟩ := h.budget
  exact ⟨h.size.pull e k he,h.degree.pull e k he,
    ⟨b ∘ e,hb.pull e k he,fun i => le (e i)⟩,
    Word.pull h.generators e k he,Word.pull h.letters e k he,
    h.algebra.weaken (e := e) ⟨k,he⟩,h.dimension.pull e k he,
    h.source.pull e k he,h.target.pull e k he,
    fun f r hf => h.coeffAt (e ∘ f) (r ∘ k) (fun j i => (hf _ _).trans (he j (f i))),
    fun f r hf => h.actionAt (e ∘ f) (r ∘ k) (fun j i => (hf _ _).trans (he j (f i)))⟩

theorem liftFin (k : α → ℕ) : Access (Γ.bindFin k) (x ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem reindex {β : Type} (e : β → α) : Access (Γ.reindex e) (x ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem coeff (r : ∀ i, Fin (x i).q.m) (s : ∀ i, Fin (x i).q.n)
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => (x i).row ((x i).coefficient (r i) (s i))) :=
  h.coeffAt id id (fun _ _ => rfl) r s hr hs

theorem act (g : ∀ i, (x i).G) (s : ∀ i, Fin (x i).q.n)
    (hg : Scan.Table Γ (fun i => (x i).u (g i))) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => (x i).row ((x i).action (g i) (s i))) :=
  h.actionAt id id (fun _ _ => rfl) g s hg hs

end Access
end GI.RAM.Auxiliary.SingleExponential
