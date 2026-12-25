module

public import GIE.Routes.Initial

@[expose] public section

/-! # A square array of clean ports on distinct branch vertices -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}
variable {I : Type} {a : I ↪ V} {f : I → Line G} {i j r : I} {p q : Line G}
variable [Fintype I]

variable {m h : ℕ}

theorem rows (P : Port m → Prop) (n : m = 4*h)
    (s : m*m ≤ 2 * (univ.filter P).card) :
    ∃ b : Fin h ↪ Fin m, ∃ r : Port h ↪ Port m, (∀ i, (r i).1 = b i.1) ∧ ∀ i, P (r i) := by
  let R (i : Fin m) := univ.filter fun j => P (i,j)
  let S := univ.filter fun i => h ≤ (R i).card
  have l : (univ.filter P).card = ∑ i, (R i).card := by
    simp only [R,card_filter,Port,Fintype.sum_prod_type]
  have q : (∑ i, (R i).card) ≤ S.card*m + m*h := by
    have e (i : Fin m) (_ : i ∈ univ) : (R i).card ≤ (if i ∈ S then m else 0) + h := by
      split
      · have t := card_le_univ (R i)
        rw [Fintype.card_fin] at t
        omega
      · next a =>
        simp only [S,mem_filter,mem_univ,true_and] at a
        omega
    simpa only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      smul_eq_mul,card_univ,Fintype.card_fin] using sum_le_sum e
  have z : h ≤ S.card := by
    by_contra! u
    have g := Nat.mul_lt_mul_of_pos_right u (show 0 < m by omega)
    rw [l] at s
    nlinarith
  obtain ⟨b,hb⟩ := choose_inside S z
  choose p hp using fun i => choose_inside (R (b i)) (mem_filter.mp (hb i)).2
  let r (i : Port h) : Port m := (b i.1,p i.1 i.2)
  have v : Function.Injective r := by
    rintro ⟨i,j⟩ ⟨k,l⟩ t
    have e := Prod.mk.inj t
    obtain rfl := b.injective e.1
    exact Prod.ext rfl ((p i).injective e.2)
  exact ⟨b,⟨r,v⟩,fun _ => rfl,fun i => (mem_filter.mp (hp i.1 i.2)).2⟩

abbrev flipPort (e : Pair h) : Port h := e.val.swap

theorem no_reverse (e g : Pair h) : e.val ≠ flipPort g := by
  obtain ⟨⟨i,j⟩,v⟩ := e
  obtain ⟨⟨a,b⟩,u⟩ := g
  change i < j at v
  change a < b at u
  change (i,j) ≠ (b,a)
  rintro t
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
  exact lt_asymm v u

theorem flip_inj {e g : Pair h} (v : flipPort e = flipPort g) : e = g :=
  Subtype.ext (Prod.swap_injective v)

end GIE.Routes
