module

public import GITheory.LogSquared.Positions.Named

@[expose] public section

/-!
# Listing the two sorts of marks with a common length bound
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Pairs
variable {U W : Type} (u : List U) (w : List W)

def add (m : U ⊕ W) (x : List U × List W) : List U × List W :=
  match m with
  | .inl v => (v :: x.1,x.2)
  | .inr f => (x.1,f :: x.2)

def alphabet := u.map (Sum.inl : U → U ⊕ W) ++ w.map Sum.inr

def scan : ℕ → List (List U × List W)
  | 0 => [([],[])]
  | n+1 => ([],[]) :: (alphabet u w).flatMap fun m => (scan n).map (add m)

theorem complete (hu : ∀ v, v ∈ u) (hw : ∀ f, f ∈ w) (n : ℕ)
    (x : List U × List W) :
    x ∈ scan u w n ↔ x.1.length + x.2.length ≤ n := by
  induction n generalizing x with
  | zero => simp [scan,Prod.ext_iff]
  | succ n ih =>
    rw [scan,List.mem_cons,List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨m,_,hm⟩)
      · simp
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      have hs := (ih y).mp hy
      cases m <;> simp only [add,List.length_cons] <;> omega
    intro h
    rcases x with ⟨_|⟨v,l⟩,j⟩
    · cases j with
      | nil => exact Or.inl rfl
      | cons f t =>
        refine Or.inr ⟨.inr f, by simp [alphabet,hw],List.mem_map.mpr ⟨([],t),(ih _).mpr ?_,rfl⟩⟩
        simpa using h
    · refine Or.inr ⟨.inl v,by simp [alphabet,hu],List.mem_map.mpr ⟨(l,j),(ih _).mpr ?_,rfl⟩⟩
      simp only [List.length_cons] at h ⊢
      omega

private theorem copies (l : List (U ⊕ W)) (b : List (List U × List W)) :
    (l.flatMap fun m => b.map (add m)).length = l.length * b.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,List.length_map,ih,
      List.length_cons,Nat.add_mul,one_mul,add_comm]

theorem count (n : ℕ) :
    (scan u w n).length ≤ (u.length+w.length+1)^n := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,List.length_cons,copies,pow_succ',Nat.add_mul,one_mul]
    simp only [alphabet,List.length_append,List.length_map]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

end Pairs

end GI.LogSquared.Positions
end

