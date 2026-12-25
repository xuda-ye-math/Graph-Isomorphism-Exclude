module

public import GIE.Pieces.Label

@[expose] public section

/-! # The core vertices and the component names have independent orderings -/

noncomputable section
namespace GIE.Pieces.Cut

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

variable {A B : Cut n} {p q : Maps n} {x y i j : Fin n}

def key (A : Cut n) : Mark n := fun x => A.core x ∨ A.first x

open scoped Classical in
def merge (s : MapsTo A.core B.core p) (r : MapsTo A.first B.first q)
    (j : Subtype B.key) : Subtype A.key :=
  if h : B.core j then ⟨p j,.inl ((s _).mpr h)⟩
  else ⟨q j,.inr ((r _).mpr (j.2.resolve_left h))⟩

theorem merge_back (s : MapsTo A.core B.core p) (r : MapsTo A.first B.first q)
    (j : Subtype B.key) : merge s.symm r.symm (merge s r j) = j := by
  apply Subtype.ext
  by_cases a : B.core j
  · simp [merge,a,(s _).mpr a]
  · have t := (r _).mpr (j.2.resolve_left a)
    simp [merge,a,t.1.2]

theorem arrange (s : MapsTo A.core B.core p) (r : MapsTo A.first B.first q) :
    ∃ w : Maps n, MapsTo A.core B.core w ∧ MapsTo A.first B.first w ∧
      (∀ j, B.core j → w j = p j) ∧ (∀ j, B.first j → w j = q j) := by
  let e : Subtype B.key ≃ Subtype A.key :=
    ⟨merge s r,merge s.symm r.symm,merge_back s r,merge_back s.symm r.symm⟩
  obtain ⟨w,_,h⟩ := extend e
  have a (x) (u : B.core x) : w x = p x := by
    simpa [e,merge,u] using h ⟨x,.inl u⟩
  have c (x) (u : B.first x) : w x = q x := by
    simpa [e,merge,u.1.2] using h ⟨x,.inr u⟩
  exact ⟨w,changeMap s a,changeMap r c,a,c⟩

theorem rim_live (h : A.rim i x) : A.first i := by
  obtain ⟨_,_,r,_⟩ := h
  exact field_live r

theorem Transport.base (h : Transport A B p) (c : ∀ x, B.core x → q x = p x) :
    OnCore A B q := by
  refine ⟨changeMap h.core c,changeMap h.iso.mark (fun x w => c x (B.seed _ w)),?_,?_⟩
  · intro x v
    rw [c x v]
    exact h.iso.color x (B.sub _ v)
  · intro x y v w
    rw [c x v,c y w]
    exact h.iso.edge x y (B.sub _ v) (B.sub _ w)

theorem OnCore.relate (a : OnCore A B p) (d : A.core i ↔ B.core j)
    (s : A.first i ↔ B.first j) (c : B.core j → i = p j)
    (r : B.first j → MapsTo (A.rim i) (B.rim j) p) : Related A B p i j := by
  refine ⟨d,s,?_,?_,c,?_,?_⟩
  · by_cases y : B.core j
    · rw [c y,a.mark j]
    · exact iff_of_false (fun h => y (d.mp (A.seed _ h))) (fun h => y (B.seed _ h))
  · intro y
    rw [c y]
    exact a.color _ y
  · intro x
    simp only [near,d,a.core x]
    exact and_congr_right fun hj => and_congr_right fun hx => by rw [c hj,a.edge _ _ hj hx]
  · by_cases y : B.first j
    · exact r y
    · exact fun _ => iff_of_false (fun h => y (s.mp (rim_live h))) (fun h => y (rim_live h))

theorem Transport.same (h : Transport A B p) (c : ∀ x, B.core x → q x = p x) :
    Occurrences.Same A.label B.label (Lift.act 3 q) := by
  obtain ⟨u,l,z⟩ := h.permute
  obtain ⟨w,m,f,t,o⟩ := arrange (h.base c).core l
  apply Occurrences.Same.via w
  intro j
  refine ((h.base c).relate (m j) (f j) (t j) ?_).eq
  intro a
  rw [o j a]
  exact changeMap (z j a).mark (fun x w => c x w.1)

theorem base_of_rows (u : Maps n) (w : ∀ j, Related A B p (u j) j) : OnCore A B p := by
  have m : MapsTo A.core B.core p :=
    changeMap (fun j => (w j).core : MapsTo A.core B.core u) (fun j h => ((w j).head h).symm)
  refine ⟨m,changeMap (fun j => (w j).mark : MapsTo _ _ u)
    (fun j h => ((w j).head (B.seed j h)).symm),?_,?_⟩
  · intro x hx
    rw [← (w x).head hx]
    exact (w x).color hx
  · intro x y hx hy
    have a := (w x).near y
    simpa [near,(w x).head hx,(m x).mpr hx,(m y).mpr hy,hx,hy] using a

end GIE.Pieces.Cut
