module

public import GIMachine.First.Atom.Number
public import GITheory.Group.Services.Search.Quotient

@[expose] public section

/-!
# Selecting a marked element in an exposed faithful group

A selector reads the ordered generators, the degree and one additional
unary parameter. The acceptance predicate is semantic. The computation
must identify the required element without receiving any certificate
or target permutation as an input.
-/

namespace GI.RAM.First.Atom.General

open Formula GI.Service

structure Selector where
  accept : ∀ (v : View) [Nontrivial v.G] (s : List v.G),
    listGroup s = ⊤ → ℕ → v.G → Prop
  compute : ∀ {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (d : α → ℕ) (y : ∀ a, (v a).G),
    (∀ a, accept (v a) (s a) (hs a) (d a) (y a)) →
    Num Γ (fun a => (v a).n) →
    Image.PermList Γ (fun a => (s a).map (v a).act) →
    Num Γ d → Scan.Table Γ (fun a => (v a).act (y a))

def Selector.chosen (C : Selector) {G T : Type} [Group G] [Group T]
    {φ : G →* T} {n : ℕ} (E : GI.Service.Exposure φ n) (d : ℕ) (y : E.A) : Prop :=
  @C.accept (View.ofDomain E.domain) E.nontrivial E.gens E.generated d y

def Selecting : Prop :=
  ∀ (C : Selector) {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    {T : α → Type} [∀ a, Group (T a)] [∀ a, Nontrivial (T a)]
    (φ : ∀ a, (v a).G →* T a) (hφ : ∀ a, Function.Surjective (φ a))
    (t : ∀ a, List (v a).G) (ht : ∀ a, listGroup (t a) = (φ a).ker)
    (d : α → ℕ)
    (y : ∀ a, ((v a).D.expose (s a) (hs a) (φ a) (hφ a) (t a) (ht a)).A),
    (∀ a, C.chosen ((v a).D.expose (s a) (hs a) (φ a) (hφ a) (t a) (ht a)) (d a) (y a)) →
    Num Γ (fun a => (v a).n) →
    Image.PermList Γ (fun a => (s a).map (v a).act) →
    Image.PermList Γ (fun a => (t a).map (v a).act) →
    Num Γ d →
    Scan.Table Γ (fun a => (v a).act
      (((v a).D.expose (s a) (hs a) (φ a) (hφ a) (t a) (ht a)).lift (y a)))

end GI.RAM.First.Atom.General
