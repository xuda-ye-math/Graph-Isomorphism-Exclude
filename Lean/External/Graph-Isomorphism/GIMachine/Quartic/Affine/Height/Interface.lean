module

public import GIMachine.First.Atom.Number
public import GIMachine.First.Image.Membership
public import GIReduce.Bound.Height.Parts

@[expose] public section

/-!
# Machine interfaces for the height filtration

The source and each simple target follow their own domain order.
A visible projection records the target degree and the images of
the original ordered generators, sufficient for later evaluations
on any subgroup of the source. The only ambient comparisons in a
residual step concern earlier generators acting on this source.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Faithful GI.Height.Compute GI.Vector.Affine.Search

abbrev NodeAt (v : Atom.View) := Node v.G (Fintype.card v.X)

abbrev MapAt (v : Atom.View) := Projection v.G (Fintype.card v.X)

abbrev target {G : Type} [Group G] {n : ℕ} (y : Projection G n) := Atom.View.ofDomain y.domain

abbrev action {G : Type} [Group G] {n : ℕ} (y : Projection G n) :=
  (target y).act.comp y.p

variable {α : Type} {Γ : Context α}

abbrev Shown (Γ : Context α) (v : α → Atom.View) (s : ∀ a, List (v a).G) :=
  PermList Γ (fun a => (s a).map (v a).act)

structure Known (Γ : Context α) (v : α → Atom.View) (s : ∀ a, List (v a).G)
    (y : ∀ a, MapAt (v a)) : Prop where
  degree : Num Γ (fun a => (target (y a)).n)
  images : PermList Γ (fun a => (s a).map (action (y a)))

structure Visible (Γ : Context α) (v : α → Atom.View) (s : ∀ a, List (v a).G)
    (l : ∀ a, List (MapAt (v a))) : Prop where
  count : Num Γ (fun a => (l a).length)
  items : Known (Γ.bindFin fun a => (l a).length) (fun z => v z.1)
    (fun z => s z.1) (fun z => (l z.1).get z.2)

def Enumerates : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G)
    (hs : ∀ a, listGroup (s a) = ⊤) (B : ∀ a, NodeAt (v a)),
    Num Γ (fun a => (v a).n) → Shown Γ v s → Shown Γ v (fun a => (B a).gens) →
    Visible Γ v s (fun a => simpleMaps (v a).D (s a) (hs a) (B a))

def Rates : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G)
    (hs : ∀ a, listGroup (s a) = ⊤) (y : ∀ a, MapAt (v a)),
    Known Γ v s y →
    Num Γ (fun a => ((y a).rate pricer (s a) (hs a)).cost) ∧
    Num Γ (fun a => bit (((y a).rate pricer (s a) (hs a)).innerTest = true)) ∧
    Num Γ (fun a => bit ((y a).later (s a) (hs a) = true))

def Checks : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) (F : ∀ a, Subgroup (v a).G)
    [∀ a, (F a).Normal] (s : ∀ a, List (F a)) (hs : ∀ a, listGroup (s a) = ⊤)
    (y : ∀ a, MapAt ((v a).restrict (F a))),
    Num Γ (fun a => (v a).n) → Shown Γ (fun a => (v a).restrict (F a)) s →
    Known Γ (fun a => (v a).restrict (F a)) s y →
    Num Γ (fun a => bit (((y a).rate pricer (s a) (hs a)).innerTest = true)) →
    ∀ g : ∀ a, (v a).G, Scan.Table Γ (fun a => (v a).act (g a)) →
    Num Γ (fun a => bit ((y a).check ((y a).rate pricer (s a) (hs a))
      ((v a).D.restrict (F a)) (s a) (g a) = true))

structure Operations : Prop where
  enumerate : Enumerates
  rate : Rates
  check : Checks

end GI.RAM.First.Quartic.Inflation.Affine.Height
