module

public import GIE.Example.Match

@[expose] public section

/-! # Tests for the two global choices and the two automorphism orders -/

noncomputable section
namespace GIE.Example

open Equiv SimpleGraph

variable {r s : ℕ}

def left (a : EndPoint) : Vertex := .inl a
def page (i : Page) (k : Role) : Vertex := .inr (i,k)

theorem make_surj (a : Degrees r) (b : Degrees s) :
    Function.Surjective (make (r := r) (s := s)) := by
  intro f
  have ends (x : EndPoint) : ∃ y, f (left x) = left y := by
    have v := roles a b f (left x)
    cases e : f (left x) with
    | inl y => exact ⟨y,rfl⟩
    | inr y => rw [e] at v; simp only [role,left] at v; omega
  have paths (i : Page) (k : Role) : ∃ j, f (page i k) = page j k := by
    have v := roles a b f (page i k)
    cases e : f (page i k) with
    | inl y => rw [e] at v; simp [role,page] at v; omega
    | inr y =>
      rw [e] at v
      simp only [role,page] at v
      have l : y.2 = k := Fin.ext (by omega)
      exact ⟨y.1,by rw [← l]; rfl⟩
  choose d hd using ends
  choose w hw using fun i => paths i 0
  have injd : Function.Injective d :=
    fun i j e => Sum.inl.inj (f.injective ((hd i).trans ((congrArg left e).trans (hd j).symm)))
  have injw : Function.Injective w := by
    intro i j e
    have u := f.injective ((hw i).trans ((congrArg (fun m => page m 0) e).trans (hw j).symm))
    exact (Prod.mk.inj (Sum.inr.inj u)).1
  have hp (i : Page) (k : Role) : f (page i k) = page (w i) k := by
    obtain ⟨j,l⟩ := paths i k
    by_cases c : k = 0
    · subst k; exact hw i
    have g : (book r).Adj (page i k) (page i 0) := ⟨rfl,c,.inr rfl⟩
    have h := f.map_rel_iff.mpr g
    rw [l,hw] at h
    have eq : j = w i := h.1
    rw [l,eq]
  have col (i : Page) : d (color r i) = color s (w i) := by
    have g : (book r).Adj (left (color r i)) (page i 0) := .inl ⟨rfl,rfl⟩
    have h := f.map_rel_iff.mpr g
    rw [hd,hp] at h
    exact (h.resolve_right (fun z => (by decide : (0 : Role) ≠ 1) z.1)).2
  let e := Equiv.ofBijective d ⟨injd,Finite.surjective_of_injective injd⟩
  let t := Equiv.ofBijective w ⟨injw,Finite.surjective_of_injective injw⟩
  refine ⟨⟨(e,t),col⟩,?_⟩
  apply RelIso.ext
  rintro (x|⟨i,k⟩)
  · exact (hd x).symm
  · exact (hp i k).symm

theorem count (a : Degrees r) (b : Degrees s) :
    Nat.card (book r ≃g book s) = Fintype.card (Moves r s) :=
  (Nat.card_congr (Equiv.ofBijective make ⟨make_inj,make_surj a b⟩)).symm.trans
    Nat.card_eq_fintype_card

theorem opening :
    Nonempty (book 3 ≃g book 1) ∧ ¬Nonempty (book 3 ≃g book 2) ∧
    Nat.card (book 3 ≃g book 3) = 6 ∧ Nat.card (book 2 ≃g book 2) = 8 := by
  obtain ⟨a,b,c⟩ := degrees
  obtain ⟨h,k,t,s⟩ := number
  refine ⟨?_,?_,(count c c).trans t,(count b b).trans s⟩
  · have v : 0 < Nat.card (book 3 ≃g book 1) := by rw [count c a,h]; decide
    exact (Nat.card_pos_iff.mp v).1
  · rintro ⟨g⟩
    obtain ⟨z,_⟩ := make_surj c b g
    exact (Fintype.card_eq_zero_iff.mp k).false z

end GIE.Example
