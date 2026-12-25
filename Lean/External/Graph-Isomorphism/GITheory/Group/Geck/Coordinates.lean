module

public import GITheory.Group.Geck.Longest
public import GITheory.Group.Chevalley.Model

@[expose] public section

/-!
# Coordinates for the long-root chart

Read the positive and negative root vectors, the distinguished
Cartan entry, the remaining Cartan and zero-weight entries, and
both ends of every length-two string. The inverse uses reflection
in the same root to find the other endpoint.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} (i : b.support) (E : Type*)

abbrev Index (b : P.Base) := b.support ⊕ ι
abbrev Rest := ({j : b.support // j ≠ i} → E) × ({j // P.pairing j i = 0} → E)
abbrev Pairs := {j // P.pairing j i = -1} → E
abbrev Model := Chevalley.Space E (Rest i E) (Pairs i E)

variable {E}

def read (x : Index b → E) : Model i E :=
  (((x (.inr i),x (.inr (P.reflectionPerm i i))),x (.inl i)),
    ((fun j => x (.inl j.val)),(fun j => x (.inr j.val))),
    (fun j => x (.inr (P.reflectionPerm i j.val))),fun j => x (.inr j.val))

variable {i} (h : Long P i)
open scoped Classical

def fill (h : Long P i) (x : Model i E) : Index b → E
  | .inl j => if hj : j = i then x.1.2 else x.2.1.1 ⟨j,hj⟩
  | .inr j =>
    if hj : j = i.val then x.1.1.1
    else if hm : j = P.reflectionPerm i i then x.1.1.2
    else if hw : P.pairing j i = -1 then x.2.2.2 ⟨j,hw⟩
    else if hw' : P.pairing j i = 1 then
      x.2.2.1 ⟨P.reflectionPerm i j,by rw [reflect,hw']⟩
    else x.2.1.2 ⟨j,by have := h j hj hm; omega⟩

theorem fill_read (x : Index b → E) : fill h (read i x) = x := by
  funext j
  cases j with
  | inl j =>
    simp only [fill,read]
    split
    · subst j; rfl
    · rfl
  | inr j =>
    simp only [fill,read]
    split
    · subst j; rfl
    split
    · subst j; rfl
    split
    · rfl
    split
    · rw [P.reflectionPerm_involutive]
    · rfl

private theorem regular {k : ι} (h : -1 ≤ P.pairing k i) (h' : P.pairing k i ≤ 1) :
    k ≠ i.val ∧ k ≠ P.reflectionPerm i i := by
  constructor
  · rintro rfl
    rw [P.pairing_same] at h'
    omega
  · rintro rfl
    rw [reflect,P.pairing_same] at h
    omega

theorem read_fill (x : Model i E) : read i (fill h x) = x := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_)
    (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · simp [read,fill]
  · simp [read,fill,opposite]
  · simp [read,fill]
  · funext j
    simp [read,fill,j.property]
  · funext j
    have hw := j.property
    obtain ⟨hj,hm⟩ := regular (i := i) (k := j.val) (by omega) (by omega)
    simp [read,fill,hj,hm,hw]
  · funext j
    have hw : P.pairing (P.reflectionPerm i j.val) i = 1 := by rw [reflect,j.property]; omega
    obtain ⟨hj,hm⟩ := regular (i := i) (k := P.reflectionPerm i j.val) (by omega) hw.le
    have hj' : j.val ≠ i.val := fun he => hm (congrArg _ he)
    simp [read,fill,hj,hj',hw]
  · funext j
    have hw := j.property
    obtain ⟨hj,hm⟩ := regular (i := i) (k := j.val) hw.ge (by omega)
    simp [read,fill,hj,hm,hw]

def coordinates (h : Long P i) (E : Type*) [Field E] : (Index b → E) ≃ₗ[E] Model i E where
  toFun := read i
  invFun := fill h
  left_inv := fill_read h
  right_inv := read_fill h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end GI.Geck
end
