module

public import GIE.Descent.Code

@[expose] public section

/-! # The tuple call preserves binary weights and arbitrary color words -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv
open GIE.Records (Weighted)

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

open GIE.Records.Weighted

namespace Stamp

variable (s : Stamp R)

def packet (X : List (Row b)) (f : Map b) (x : Row b) :
    Weighted (Tuples.Raw (X.length+1) s.k ((X.length+1)*s.u)) :=
  ⟨s.code X (x.rep*f),x.color,x.weight⟩

abbrev Alphabet (X : List (Row b)) :=
  Tuples.Key (X.length+1) s.k ((X.length+1)*s.u)

def tag (X : List (Row b)) (f : Map b) (x : Row b) := (x.color,s.symbol X (x.rep*f))

theorem mass_eq (X L : List (Row b)) (f : Map b) (v : Perm (s.Alphabet X))
    (c : Bits) (a : s.Alphabet X) :
    mass (Tuples.contents (L.map (s.packet X f))) c a =
      total L (fun x => (x.color,v (s.symbol X (x.rep*f)))) (c,v a) := by
  simp [mass,Weighted.contribution,Tuples.contents,packet,Weighted.map,List.map_map,Function.comp_def,
    total,v.injective.eq_iff,symbol]

theorem carries_eq (X Y : List (Row b)) (t : Map b) (v : Perm (s.Alphabet X)) :
    carries (Tuples.contents (X.map (s.packet X 1)))
      (Tuples.contents (Y.map (s.packet X t))) v ↔
    Equal X Y (fun x => (x.color,v (s.symbol X x.rep))) (s.tag X t) := by
  have h (c : Bits) (a : s.Alphabet X) :
      mass (Tuples.contents (X.map (s.packet X 1))) c a =
      total X (fun x => (x.color,v (s.symbol X x.rep))) (c,v a) := by
    simpa only [mul_one] using s.mass_eq X X 1 v c a
  have w (c : Bits) (a : s.Alphabet X) :
      mass (Tuples.contents (Y.map (s.packet X t))) c a =
      total Y (s.tag X t) (c,a) := s.mass_eq X Y t 1 c a
  constructor
  · rintro e ⟨c,a⟩
    obtain ⟨u,rfl⟩ := v.surjective a
    rw [← h,← w,e]
  · intro e c a
    rw [h,w,e]

theorem tag_eq {x y : Row b} (u : Used R X (x.rep*f)) (d : Used R X (y.rep*g)) :
    s.tag X f x = s.tag X g y ↔ name s.fixes f x = name s.fixes g y := by
  simp only [tag,name,Prod.mk.injEq,s.correct u d]

theorem step {P : Subgroup (Map b)} (p : Base R X P) (z : P) (u : Live Y)
    (w : Carries R X Y f) :
    carries (Tuples.contents (X.map (s.packet X 1)))
      (Tuples.contents (Y.map (s.packet X f⁻¹)))
      (Tuples.action (marker p z) (letters s p z)) ↔
    Carries s.fixes X Y (z.val*f) := by
  rw [carries_eq,Carries.align]
  have l (x : Row b) (m : x ∈ X) : Used R X x.rep := ⟨x,m,rfl⟩
  have a (x : Row b) (m : x ∈ X) := (l x m).mul p.live (p.stable z)
  have d (y : Row b) (m : y ∈ Y) : Used R X (y.rep*f⁻¹) := w.symm.present u m
  apply rekey
  · intro x hx y hy
    rw [s.equivariant (l x hx) p z,s.equivariant (l y hy) p z]
    exact s.tag_eq (a x hx) (a y hy)
  · intro x hx y hy
    rw [s.equivariant (l x hx) p z]
    exact s.tag_eq (a x hx) (d y hy)
  · exact fun x hx y hy => s.tag_eq (d x hx) (d y hy)

end Stamp

end GIE.Descent
