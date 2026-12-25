module

public import GIMachine.Quartic.Affine.Height.Enumerate.Presentation
public import GIMachine.Quartic.Affine.Height.Enumerate.Recovery

@[expose] public section

/-!
# Ordered lifts and the forward map

Use the index of each exposed generator as the selector parameter.
Together with the exposed presentation this gives the two aligned
lists for evaluating the quotient action on source generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate

open Formula Image GI.Height.Compute GI.Vector.Affine.Search

def pick : Atom.General.Selector where
  accept _ _ s _ d y := ∃ i : Fin s.length, i.val = d ∧ s.get i = y
  compute v _ s _ d y hy hn hg hd := by
    choose i hi he using hy
    have h := Atom.Probe.get (l := s) (f := fun a => (v a).act) hg hn (i := i)
      (hd.congr (fun a => (hi a).symm))
    apply Word.congr h
    intro a
    exact congrArg (fun x => (Codec.permutation (v a).n).put ((v a).act x)) (he a)

variable {α : Type} {Γ : Context α}
    (v : α → Atom.View) (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    {T : α → Type} [∀ a, Group (T a)]
    (φ : ∀ a, (v a).G →* T a) (hφ : ∀ a, Function.Surjective (φ a))
    (t : ∀ a, List (v a).G) (ht : ∀ a, listGroup (t a) = (φ a).ker)
    (hn : Num Γ (fun a => (v a).n)) (hg : Shown Γ v s) (hu : Shown Γ v t)

include hn hg hu in
theorem lifted [∀ a, Nontrivial (T a)] :
    Shown Γ v (fun a =>
      let E := model (v a) (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
      E.gens.map E.lift) := by
  let E := fun a => model (v a) (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
  let k := fun a => (E a).gens.length
  have hw : Shown Γ (fun a => view (E a)) (fun a => (E a).gens) :=
    (Labels.readNat (presentation v s hs φ hφ t ht hn hg hu)).2
  have hk := Atom.Probe.count (l := fun a => (E a).gens)
    (f := fun a => (view (E a)).act) hw
  have h := Atom.General.select pick (fun z : Σ a, Fin (k a) => v z.1)
    (fun z => s z.1) (fun z => hs z.1) (T := fun z => T z.1)
    (fun z => φ z.1) (fun z => hφ z.1) (fun z => t z.1) (fun z => ht z.1)
    (fun z => z.2.val) (fun z => (E z.1).gens.get z.2) (fun z => ⟨z.2,rfl,rfl⟩)
    (hn.liftFin k) (hg.liftFin k) (hu.liftFin k) (Num.finIndex Γ k)
  apply Word.congr (Atom.Probe.mapTables (l := fun a => (E a).gens)
    (n := fun a => (v a).n) (fun a x => (v a).act ((E a).lift x)) hk h)
  intro a
  simp only [List.map_map,Function.comp_def,E]

theorem forward [∀ a, IsSimpleGroup (T a)]
    (hn : Num Γ (fun a => (v a).n)) (hg : Shown Γ v s) (hu : Shown Γ v t) :
    Num Γ (fun a =>
      let E := model (v a) (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
      (view E).n) ∧
    PermList Γ (fun a =>
      let E := model (v a) (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
      (s a).map ((view E).act.comp (E.forward (t a) (v a).D (ht a)))) := by
  let E := fun a => model (v a) (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
  have hp := presentation v s hs φ hφ t ht hn hg hu
  have hm : Num Γ (fun a => (view (E a)).n) := (Labels.readNat hp).1
  have hw : Shown Γ (fun a => view (E a)) (fun a => (E a).gens) := (Labels.readNat hp).2
  refine ⟨hm,?_⟩
  exact recover v (fun a => view (E a)) s (fun a => (E a).gens)
    (fun a => (E a).generated) (fun a => (E a).forward (t a) (v a).D (ht a))
    (fun a => (E a).lift) (fun a => (E a).forward_left _ _ _) t
    (fun a => (ht a).trans ((E a).forward_ker (t a) (v a).D (ht a)).symm)
    hn hm hg hu hw (lifted v s hs φ hφ t ht hn hg hu)

end GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate
