module

public import GIE.Descent.Indices
public import GIE.Descent.Stamp

@[expose] public section

/-! # The coordinate changes on the fibers form a cocycle -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv
open GIE.Records (Weighted)

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

open scoped Classical

def coord (R : Subgroup (Map b)) (X : List (Row b)) (x : Map b) : R :=
  if h : x*(rep X (idx R X x))⁻¹ ∈ R then ⟨_,h⟩ else 1

theorem Used.coord_val (h : Used R X f) :
    (coord R X f).val = f*(rep X (idx R X f))⁻¹ := by
  unfold coord
  rw [dite_eq_left ((cosets _ _ _).mp h.slot)]

def send (R : Subgroup (Map b)) (g : Map b) (i : Slot X) :=
  if Active R X i then idx R X (rep X i*g) else i

def delta (R : Subgroup (Map b)) (g : Map b) (i : Slot X) : R :=
  if Active R X i then coord R X (rep X i*g) else 1

theorem send_one (R : Subgroup (Map b)) (i : Slot X) : send R 1 i = i := by
  unfold send
  split
  · next h => rw [mul_one,h.2]
  · rfl

theorem delta_one (R : Subgroup (Map b)) (i : Slot X) : delta R 1 i = 1 := by
  unfold delta
  split
  · next h =>
      rw [mul_one]
      apply Subtype.ext
      rw [h.used.coord_val,h.2,mul_inv_cancel]
      rfl
  · rfl

theorem Used.map_idx (h : Used R X f) (g : Map b) :
    send R g (idx R X f) = idx R X (f*g) := by
  rw [send,ite_eq_left h.active]
  apply idx_eq
  simpa [cosets,mul_assoc] using h.slot.symm

theorem Used.map_coord (h : Used R X f) (a : Live X) (u : Carries R X X g) :
    coord R X (f*g) = coord R X f * delta R g (idx R X f) := by
  apply Subtype.ext
  rw [delta,ite_eq_left h.active,Subgroup.coe_mul,(h.mul a u).coord_val,h.coord_val,
    (h.active.used.mul a u).coord_val]
  have e := h.map_idx g
  rw [send,ite_eq_left h.active] at e
  rw [e]
  simp [mul_assoc]

theorem send_mul (a : Live X) (u : Carries R X X f) (g : Map b) (i : Slot X) :
    send R (f*g) i = send R g (send R f i) := by
  by_cases h : Active R X i
  · rw [send,ite_eq_left h,send.eq_def R f i,ite_eq_left h,
      (h.used.mul a u).map_idx,mul_assoc]
  · simp [send,h]

theorem delta_mul (a : Live X) (u : Carries R X X f) (v : Carries R X X g) (i : Slot X) :
    delta R (f*g) i = delta R f i * delta R g (send R f i) := by
  by_cases h : Active R X i
  · rw [delta,ite_eq_left h,delta.eq_def R f i,ite_eq_left h,send,ite_eq_left h,← mul_assoc,
      (h.used.mul a u).map_coord a v]
  · simp [send,delta,h]

def induced {A P : Type} [Group P] (r : P → A → A) (e : ∀ a, r 1 a = a)
    (m : ∀ x y a, r (x*y) a = r y (r x a)) : P →* Perm A where
  toFun x := ⟨r x⁻¹,r x,fun a => by rw [← m,inv_mul_cancel,e],
    fun a => by rw [← m,mul_inv_cancel,e]⟩
  map_one' := Equiv.ext fun a => show r (1 : P)⁻¹ a = a by rw [inv_one,e]
  map_mul' x y := Equiv.ext fun a =>
    show r (x*y)⁻¹ a = r x⁻¹ (r y⁻¹ a) by rw [mul_inv_rev,m]

structure Base (R : Subgroup (Map b)) (X : List (Row b)) (P : Subgroup (Map b)) : Prop where
  live : Live X
  stable : ∀ f : P, Carries R X X f.val

variable {P : Subgroup (Map b)}

def marker (p : Base R X P) : P →* Perm (Slot X) :=
  induced (fun g => send R g.val) (send_one R) (fun g h => send_mul p.live (p.stable g) h.val)

def carry (s : Stamp R) (g : Map b) (j : Fin ((X.length+1)*s.u)) : Fin ((X.length+1)*s.u) :=
  let a : Slot X × Fin s.u := finProdFinEquiv.symm j
  finProdFinEquiv (send R g a.1, (s.ρ (delta R g a.1))⁻¹ a.2)

theorem carry_at (s : Stamp R) (g : Map b) (i : Slot X) (t : Fin s.u) :
    carry (X := X) s g (finProdFinEquiv (i,t)) =
      finProdFinEquiv (send R g i,(s.ρ (delta R g i))⁻¹ t) := by simp [carry]

def letters (s : Stamp R) (p : Base R X P) : P →* Perm (Fin ((X.length+1)*s.u)) :=
  induced (fun g => carry (X := X) s g.val) (by
    intro a
    obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective a
    rw [carry_at,Subgroup.coe_one,send_one,delta_one]
    simp) (by
    intro g h a
    obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective a
    simp only [carry_at,Subgroup.coe_mul,send_mul p.live (p.stable g),
      delta_mul p.live (p.stable g) (p.stable h),map_mul,mul_inv_rev,Perm.mul_apply])

end GIE.Descent
