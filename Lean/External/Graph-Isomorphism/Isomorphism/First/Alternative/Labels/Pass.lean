module

public import Isomorphism.First.Alternative.Labels.Source

@[expose] public section

/-!
# One round of invariant equivalence closure

Each candidate pair tests the old relation, equality, reversal,
two-step paths and the simultaneous images under the given letters.
Both endpoints of a generator test use the same indexed letter.
-/

noncomputable section

namespace GI.RAM.FrameTable.Labels

open Formula

variable {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ a, Faithful.Input (d a)}
    {i j : ∀ a, Fin (x a).degree}

def image {d : ℕ} (x : Faithful.Input d) (p : Fin x.degree → Fin x.degree → Prop)
    (i j : Fin x.degree) (g : x.cover.group) :=
  p (x.domain.ρ.act i g) (x.domain.ρ.act j g)

theorem Source.orient (h : Source Γ x) {k : ∀ a, Fin (x a).cover.generators.length}
    (hk : Num Γ (fun a => (k a).val))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val))
    (p : ∀ a, Fin (x a).degree → Fin (x a).degree → Prop)
    (test : ∀ u v : ∀ a, Fin (x a).degree, Num Γ (fun a => (u a).val) →
      Num Γ (fun a => (v a).val) → Check Γ (fun a => p a (u a) (v a))) :
    Check Γ (fun a => image (x a) (p a) (i a) (j a) ((x a).cover.generators.get (k a)) ∨
      image (x a) (p a) (i a) (j a) ((x a).cover.generators.get (k a))⁻¹) := by
  apply Check.either
  · exact test _ _ (h.positive hk hi) (h.positive hk hj)
  exact test _ _ (h.negative hk hi) (h.negative hk hj)

theorem Source.letter (h : Source Γ x)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val))
    (p : ∀ a, Fin (x a).degree → Fin (x a).degree → Prop)
    (test : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ u v : ∀ b, Fin (x (e b)).degree, Num Δ (fun b => (u b).val) →
        Num Δ (fun b => (v b).val) → Check Δ (fun b => p (e b) (u b) (v b))) :
    Check Γ (fun a => ∃ g ∈ Sift.letters (x a).cover.generators,
      p a ((x a).domain.ρ.act (i a) g) ((x a).domain.ρ.act (j a) g)) := by
  let c := fun a => (x a).cover.generators.length
  have inc : Inclusion Γ (Γ.bindFin c) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have step := (h.liftFin c).orient (k := Sigma.snd)
    (i := fun z : Σ a, Fin (c a) => i z.1) (j := fun z : Σ a, Fin (c a) => j z.1)
    (Num.finIndex Γ c) (hi.liftFin c) (hj.liftFin c) (fun z => p z.1)
    (test Sigma.fst inc)
  have v := Check.existsFin h.count (p := fun a k =>
    image (x a) (p a) (i a) (j a) ((x a).cover.generators.get k) ∨
    image (x a) (p a) (i a) (j a) ((x a).cover.generators.get k)⁻¹) step
  exact v.congr fun a => listed (x a).cover.generators (image (x a) (p a) (i a) (j a))

abbrev Relation (n : ℕ) := Finset (Fin n × Fin n)

def related {n : ℕ} (R : Relation n) (i j : Fin n) := (i,j) ∈ R

def pass {d : ℕ} (x : Faithful.Input d) :=
  GI.Blocks.pass x.domain.ρ x.domain.points x.cover.generators

variable {R : ∀ a, Relation (x a).degree}

theorem path (h : Source Γ x) (hr : Grid Γ (fun a => related (R a)))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Check Γ (fun a => ∃ k ∈ (x a).domain.points,
      (i a,k) ∈ R a ∧ (k,j a) ∈ R a) := by
  let n := fun a => (x a).degree
  have cur := Num.finIndex Γ n
  have hn := h.degree.liftFin n
  have left := (hr.liftFin n).read hn (i := fun z => i z.1) (j := Sigma.snd) (hi.liftFin n) cur
  have right := (hr.liftFin n).read hn (i := Sigma.snd) (j := fun z => j z.1) cur (hj.liftFin n)
  apply (Check.existsFin h.degree
    (p := fun a k => (i a,k) ∈ R a ∧ (k,j a) ∈ R a) (left.both right)).congr
  intro a
  exact exists_congr fun k => (and_iff_right ((x a).domain.covers k)).symm

theorem pass_at (h : Source Γ x) (hr : Grid Γ (fun a => related (R a)))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Check Γ (fun a => related (pass (x a) (R a)) (i a) (j a)) := by
  have base := hr.read h.degree hi hj
  have refl := Check.finEq hi hj
  have flip := hr.read h.degree hj hi
  have trans := path h hr hi hj
  have image := h.letter hi hj (fun a => related (R a))
    (fun _ inc _ _ hu hv => (hr.weaken inc).read (h.degree.weaken inc) hu hv)
  exact (base.either (refl.either (flip.either (trans.either image)))).congr
    fun _ => (GI.Blocks.mem_pass _ _ _ _).symm

theorem pass_grid (h : Source Γ x) (hr : Grid Γ (fun a => related (R a))) :
    Grid Γ (fun a => related (pass (x a) (R a))) := by
  apply Grid.build h.degree
  intro β Δ e inc u v hu hv
  exact pass_at (h.weaken inc) (R := fun z => R (e z)) (hr.weaken inc) hu hv

end GI.RAM.FrameTable.Labels
