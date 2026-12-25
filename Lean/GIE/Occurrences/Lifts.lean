module

public import GIE.Occurrences.Rank
public import GITheory.Group.Composition

@[expose] public section

/-! # The lift group and its kernel on small fibers -/

noncomputable section
namespace GIE.Occurrences

open GIE.Closure Equiv

variable {n m : ℕ} {X Y Z : Type} {f : Fin n → X} {g : Fin m → Y}

open GI

variable {H : Type} [Group H] {t : ℕ}

def mark (f : Fin n → X) (t : ℕ) (i : Fin n) :=
  if multi f (f i) ≤ t then 0 else rank f i

def twin (f : Fin n → X) (t : ℕ) (i j : Fin n) :=
  f i = f j ∧ mark f t i = mark f t j

theorem twin_iff {i j : Fin n} :
    twin f t i j ↔ f i = f j ∧ (multi f (f i) ≤ t ∨ i = j) := by
  apply and_congr_right
  intro h
  by_cases he : multi f (f i) ≤ t
  · simp [mark,← h,he]
  simp only [mark,← h,he,ite_false,false_or]
  exact ⟨unique h,congrArg _⟩

theorem tiny (ht : 1 ≤ t) (i : Fin n) : amount (twin f t i) ≤ t := by
  by_cases h : multi f (f i) ≤ t
  · exact (subset (Q := fun j => f j = f i) fun _ e => e.1.symm).trans h
  apply le_trans _ ht
  have : Subsingleton {j // twin f t i j} := ⟨fun j k => Subtype.ext
    (((twin_iff.mp j.2).2.resolve_left h).symm.trans ((twin_iff.mp k.2).2.resolve_left h))⟩
  simpa [amount] using Nat.card_le_card_of_injective (fun _ : {j // twin f t i j} => ()) (fun _ _ _ => Subsingleton.elim ..)

variable (f : Fin n → X) (t : ℕ) (π : H →* Perm X)

def cover : Subgroup (H × Perm (Fin n)) where
  carrier := {p | ∀ i, f (p.2 i) = π p.1 (f i) ∧ mark f t (p.2 i) = mark f t i}
  one_mem' := by simp
  mul_mem' {a b} ha hb i := by
    change f (a.2 (b.2 i)) = π (a.1*b.1) (f i) ∧ mark f t (a.2 (b.2 i)) = mark f t i
    rw [map_mul,Perm.mul_apply,(ha _).1,(hb _).1,(ha _).2,(hb _).2]
    exact ⟨rfl,rfl⟩
  inv_mem' {a} ha i := by
    change f (a.2⁻¹ i) = π a.1⁻¹ (f i) ∧ mark f t (a.2⁻¹ i) = mark f t i
    obtain ⟨j,rfl⟩ := a.2.surjective i
    simp [(ha j).1,(ha j).2]

def base := (MonoidHom.fst H (Perm (Fin n))).comp (cover f t π).subtype
def top := (MonoidHom.snd H (Perm (Fin n))).comp (cover f t π).subtype

abbrev Slice (i : Fin n) := {j // twin f t i j}

variable {f t π}

theorem ker_iff (u : (base f t π).ker) (i j : Fin n) :
    twin f t i j ↔ twin f t i (u.val.val.2 j) := by
  have h : u.val.val.1 = 1 := MonoidHom.mem_ker.mp u.2
  have z := u.val.property j
  rw [h,map_one,Perm.one_apply] at z
  rw [twin,twin,z.1,z.2]

def copies (f : Fin n → X) (t : ℕ) (π : H →* Perm X) :
    (base f t π).ker →* (∀ i, Perm (Slice f t i)) where
  toFun u i := u.val.val.2.subtypeEquiv (ker_iff u i)
  map_one' := by ext i z; rfl
  map_mul' _ _ := by ext i z; rfl

theorem cover_small (ht : 1 ≤ t) (h : GammaHat t H) : GammaHat t (cover f t π) := by
  classical
  apply GammaHat.extension (base f t π) _ h
  apply GammaHat.of_injective (copies f t π)
  · intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact (show x.val.val.1 = 1 from MonoidHom.mem_ker.mp x.property).trans
        (show y.val.val.1 = 1 from MonoidHom.mem_ker.mp y.property).symm
    · apply Equiv.ext
      intro i
      let z : Slice f t i := ⟨i,rfl,rfl⟩
      exact congrArg (fun a : Slice f t i => a.val) (Equiv.congr_fun (congrFun eq i) z)
  · apply GammaHat.pi
    intro i
    apply GammaHat.perm
    rw [← Nat.card_eq_fintype_card]
    exact tiny ht i

end GIE.Occurrences
