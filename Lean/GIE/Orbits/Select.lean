module

public import GIE.Orbits.Test

@[expose] public section

/-! # Testing a computable list of seeds before passing to a residual case -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}
open GI.RAM.First.Affine.Chart
open GIE.Tuples (Tuple rename)
variable {u : α → ℕ}

open scoped Classical
variable {ι : Type} {p : ι → Gap} {b : ι → ℕ}

def Solves (p : ι → Gap) :=
  ∃ c : ∀ x, Certificate (p x),
    Transform (fun x => (p x).expanded) (fun x => description (c x).mark)

def Trials (p : ι → Gap) {b : ι → ℕ} (s : ∀ x, Fin (b x) → Probe (p x)) :=
  ∀ {α : Type} {Γ : Context α} (f : α → ι), Ready Γ (p ∘ f) →
    Num Γ (b ∘ f) ∧
    ∀ j : ∀ i, Fin (b (f i)), Num Γ (fun i => (j i).val) →
      Probe.Visible (e := p ∘ f) Γ (fun i => s (f i) (j i))

def hit {q : Gap} {m : ℕ} (s : Fin m → Probe q) := ∃ j, (s j).success

variable {s : ∀ x, Fin (b x) → Probe (p x)}

theorem Trials.bits (bld : Trials p s) (f : α → ι) (h : Ready Γ (p ∘ f)) :
    Truth (Γ.bindFin (b ∘ f)) (fun z => (s (f z.1) z.2).success) :=
  ((bld (fun z : Pos (b ∘ f) => f z.1) (h.lift (b ∘ f))).2
    (fun z => z.2) (Num.finIndex Γ _)).test (h.toGiven.lift _)

theorem Trials.run (bld : Trials p s)
    (endgame : Solves (fun x : {x // ¬ hit (s x)} => p x.val)) : Solves p := by
  obtain ⟨fin,tail⟩ := endgame
  let c (x : ι) : Certificate (p x) :=
    if h : hit (s x) then (s x (first h)).result (first_hit h) else fin ⟨x,h⟩
  refine ⟨c,?_⟩
  intro α Γ f w
  have h : Ready Γ (p ∘ f) := unpack w
  have t : Truth Γ (fun i => hit (s (f i))) :=
    Truth.any (F := fun i j => (s (f i) j).success) (bld f h).1 (bld.bits f h)
  apply cases_word t
  · let a := @Subtype.val α (fun i => hit (s (f i)))
    have g : Ready (Γ.reindex a) (p ∘ f ∘ a) := unpack (w.reindex a)
    have u := bld (f ∘ a) g
    have d := first_num (Q := fun y j => (s (f (a y)) j).success)
      (fun y => y.property) u.1 (bld.bits _ g)
    have v := u.2 (fun y => first y.property) d
    apply (v.shown g.toGiven).write.congr
    intro i
    simp only [Function.comp_apply,c,a,dite_eq_left i.property,Probe.result]
  · let a := @Subtype.val α (fun i => ¬ hit (s (f i)))
    apply (tail (fun i => ⟨f (a i),i.property⟩) (w.reindex a)).congr
    intro i
    simp only [c,a,dite_eq_right i.property]

theorem by_split (d : ∀ i, Detector (p i)) (g : ∀ i, (p i).split)
    (h : ∀ {α : Type} {Γ : Context α} (f : α → ι), Ready Γ (p ∘ f) →
      Num Γ (fun i => (d (f i)).u) ∧ Images (e := p ∘ f) Γ (fun i => (d (f i)).a)) :
    Solves p := by
  refine ⟨fun i => (d i).mark (g i),?_⟩
  intro α Γ f w
  have z : Ready Γ (p ∘ f) := unpack w
  exact (Detector.build (v := fun i => d (f i)) z.toGiven (h f z).1 (h f z).2
    (fun i => g (f i))).write

end GIE.Descent.Gap
