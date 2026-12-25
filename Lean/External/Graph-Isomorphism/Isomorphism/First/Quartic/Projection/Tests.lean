module

public import Isomorphism.First.Quartic.Projection.Number
public import GIMachine.First.Image.Conditional
public import GITheory.Bound.Intersection.Quick

@[expose] public section

/-!
# Exact comparison of input lists

These formulas test literal occurrence in a supplied list. In particular
the two containment tests make exactly the same choices as Quick.check.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First First.Image

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)] [∀ a, DecidableEq (G a)]
    {xs : ∀ a, List (G a)} {g : ∀ a, G a}
    {x y : ∀ a, GeneratorCoset (G a)}

omit [∀ a, DecidableEq (G a)] in
theorem length_map {φ : ∀ a, G a →* Perm (n a)}
    (h : PermList Γ (fun a => (xs a).map (φ a))) :
    Num Γ (fun a => (xs a).length) :=
  h.count.congr fun _ => List.length_map _

omit [∀ a, Group (G a)] [∀ a, DecidableEq (G a)] in
theorem all_true (l : ∀ a, List (G a)) (p : ∀ a, G a → Bool)
    (hl : Num Γ (fun a => (l a).length))
    (hp : Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit (p z.1 ((l z.1).get z.2) = true))) :
    Num Γ (fun a => bit ((l a).all (p a) = true)) := by
  apply (bit_isZero (Num.sumFin hl (f := fun a i => bit (¬p a ((l a).get i) = true))
    (bit_not hp))).congr
  intro a
  rw [List.all_eq_true, List.forall_mem_iff_get, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _)]
  simp

theorem equal {u v : ∀ a, Perm (n a)} (hn : Num Γ n) (hu : Scan.Table Γ u)
    (hv : Scan.Table Γ v) : Num Γ (fun a => bit (u a = v a)) :=
  (bit_isZero (hu.distance_num hv hn)).congr fun _ => by rw [Scan.distance_eq]

variable (φ : ∀ a, G a →* Perm (n a)) (inj : ∀ a, Function.Injective (φ a))
    (hn : Num Γ n)

include inj hn in
omit [∀ a, DecidableEq (G a)] in
theorem identity {g : ∀ a, G a} (h : Scan.Table Γ (fun a => φ a (g a))) :
    Num Γ (fun a => bit (g a = 1)) :=
  (equal hn h (Scan.Table.identity hn)).congr fun a => by rw [map_eq_one_iff _ (inj a)]

include inj hn in
omit [∀ a, DecidableEq (G a)] in
theorem listed (hl : PermList Γ (fun a => (xs a).map (φ a)))
    (hg : Scan.Table Γ (fun a => φ a (g a))) :
    Num Γ (fun a => bit (g a ∈ xs a)) := by
  let m := fun a => (xs a).length
  have h := equal (hn.liftFin m) (ShortRead.mapped (l := xs) hn hl) (hg.liftFin m)
  apply (bit_not (bit_isZero (Num.sumFin (length_map hl)
    (f := fun a i => bit (φ a ((xs a).get i) = φ a (g a))) h))).congr
  intro a
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), List.mem_iff_get]
  simp [Function.Injective.eq_iff (inj a)]

include inj hn in
theorem visible (hy : Coset Γ (fun a => (y a).project (φ a)))
    (hg : Scan.Table Γ (fun a => φ a (g a))) :
    Num Γ (fun a => bit (Quick.visible (y a) (g a) = true)) := by
  have h := identity φ inj hn hg
  have k := listed φ inj hn (xs := fun a => (y a).generators) hy.gens hg
  apply (bit_not (bit_and (bit_not h) (bit_not k))).congr
  intro a
  simp only [Quick.visible, Bool.or_eq_true, decide_eq_true_eq, not_and_or, not_not]

include inj hn in
theorem visible_all (hy : Coset Γ (fun a => (y a).project (φ a)))
    (hl : PermList Γ (fun a => (xs a).map (φ a))) :
    Num Γ (fun a => bit ((xs a).all (Quick.visible (y a)) = true)) := by
  let m := fun a => (xs a).length
  have entries := ShortRead.mapped (l := xs) (f := fun a => φ a) hn hl
  have lift : Coset (Γ.bindFin m) (fun z => (y z.1).project (φ z.1)) :=
    ⟨hy.gens.liftFin m, hy.rep.liftFin m⟩
  apply all_true xs (fun a => Quick.visible (y a)) (length_map hl)
  exact visible (G := fun z : Σ a, Fin (m a) => G z.1) (n := fun z => n z.1)
    (fun z => φ z.1) (fun z => inj z.1) (hn.liftFin m)
    (y := fun z => y z.1) (g := fun z => (xs z.1).get z.2) lift entries

include inj hn in
theorem contained (hx : Coset Γ (fun a => (x a).project (φ a)))
    (hy : Coset Γ (fun a => (y a).project (φ a))) :
    Num Γ (fun a => bit (Quick.contained (x a) (y a) = true)) := by
  have hr : Scan.Table Γ (fun a => φ a ((x a).rep * (y a).rep⁻¹)) := by
    simp only [map_mul, map_inv]
    exact hx.rep.mul (hy.rep.inv hn) hn
  have hl := visible_all φ inj hn (xs := fun a => (x a).generators) hy hx.gens
  have hv := visible φ inj hn (y := y) (g := fun a => (x a).rep * (y a).rep⁻¹) hy hr
  exact (bit_and hv hl).congr fun _ => by rw [Quick.contained, Bool.and_eq_true]

include inj hn in
theorem singleton (hx : Coset Γ (fun a => (x a).project (φ a))) :
    Num Γ (fun a => bit (Quick.singleton (x a) = true)) := by
  let l := fun a => (x a).generators
  let m := fun a => (l a).length
  have h := identity (fun z : Σ a, Fin (m a) => φ z.1) (fun z => inj z.1) (hn.liftFin m)
    (g := fun z => (l z.1).get z.2) (ShortRead.mapped (l := l) (f := fun a => φ a) hn hx.gens)
  exact all_true l (fun _ g => decide (g = 1)) (length_map (φ := φ) (xs := l) hx.gens)
    (h.congr fun _ => by rw [decide_eq_true_eq])

include inj hn in
theorem apart (hx : Coset Γ (fun a => (x a).project (φ a)))
    (hy : Coset Γ (fun a => (y a).project (φ a))) :
    Num Γ (fun a => bit (Quick.apart (x a) (y a) = true)) := by
  have h := bit_and (singleton φ inj hn hx) (singleton φ inj hn hy)
  apply (bit_and h (bit_not (equal hn hx.rep hy.rep))).congr
  intro a
  simp only [Quick.apart, Bool.and_eq_true, decide_eq_true_eq, GeneratorCoset.project,
    Function.Injective.eq_iff (inj a), ne_eq]

end GI.RAM.QuarticProjection
