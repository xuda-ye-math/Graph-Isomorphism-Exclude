module

public import GIMachine.First.Quartic.Projection.Wide.Criterion
public import Isomorphism.First.Quartic.Projection.Order
public import GIMachine.First.Affine.Chart.Letters.Last

@[expose] public section

/-!
# Testing the affine identity on local permutation tables

The generator test reads the original cyclic list. For each lift,
both multiplication orders are compared in the quotient by the
current denominator. Empty lists are included.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula First First.Image

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ a, Group (G a)] {n : α → ℕ}

theorem multiply (u : ∀ a, G a →* Perm (n a)) (x y : ∀ a, G a)
    (hn : Num Γ n) (hx : Scan.Table Γ (fun a => u a (x a)))
    (hy : Scan.Table Γ (fun a => u a (y a))) :
    Scan.Table Γ (fun a => u a (x a * y a)) := by
  apply Word.congr (hx.mul hy hn)
  intro a
  simp only [map_mul]

theorem commute_test (u : ∀ a, G a →* Perm (n a)) (hu : ∀ a, Function.Injective (u a))
    (x : ∀ a, G a) (s l : ∀ a, List (G a)) (hn : Num Γ n)
    (hx : Scan.Table Γ (fun a => u a (x a))) (hs : PermList Γ (fun a => (s a).map (u a)))
    (hl : PermList Γ (fun a => (l a).map (u a))) :
    Num Γ (fun a => bit (∀ g ∈ s a, (g*x a)*(x a*g)⁻¹ ∈ listGroup (l a))) := by
  let k := fun a => (s a).length
  let v := fun z : Σ a, Fin (k a) => u z.1
  let b := fun z : Σ a, Fin (k a) => x z.1
  let g := fun z : Σ a, Fin (k a) => (s z.1).get z.2
  have hg := Atom.Probe.entries (l := s) (f := fun a => u a) hs hn
  have hb := hx.liftFin k
  have h₁ := multiply v g b (hn.liftFin k) hg hb
  have h₂ := multiply v b g (hn.liftFin k) hb hg
  apply Affine.Chart.Letters.every (l := s)
    (p := fun a y => (y*x a)*(x a*y)⁻¹ ∈ listGroup (l a))
    (Atom.Probe.count (l := s) (f := fun a => u a) hs)
  exact subgroup_test v (fun z => hu z.1) (fun z => l z.1)
    (hn.liftFin k) (hl.liftFin k) (fun z => g z*b z) (fun z => b z*g z) h₁ h₂

variable {d j : α → ℕ} {J : ∀ a, TopBase (d a)}

theorem local_test (x y : ∀ a, (J a).cover.group)
    (hn : Num Γ (fun a => (J a).degree))
    (hs : PermList Γ (fun a => (J a).cyclicLifts.map (J a).cover.group.subtype))
    (hl : PermList Γ (fun a => ((J a).relations (j a)).map (J a).cover.group.subtype))
    (hx : Scan.Table Γ (fun a => (J a).cover.group.subtype (x a)))
    (hy : Scan.Table Γ (fun a => (J a).cover.group.subtype (y a))) :
    Num Γ (fun a => bit (x a*(y a)⁻¹ ∈ listGroup ((J a).relations (j a)) ∧
      commutes (J a) (j a) (x a))) := by
  let u := fun a => (J a).cover.group.subtype
  let hu := fun a => (J a).cover.group.subtype_injective
  let l := fun a => (J a).relations (j a)
  exact bit_and (subgroup_test u hu l hn hl x y hx hy)
    (commute_test u hu x (fun a => (J a).cyclicLifts) l hn hx hs hl)

end GI.RAM.QuarticProjection.Wide
