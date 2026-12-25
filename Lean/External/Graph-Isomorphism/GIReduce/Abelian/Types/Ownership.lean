module

public import GIReduce.Abelian.Types.MaskTransport
public import GIReduce.Abelian.Types.NumberSites
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Width

@[expose] public section

/-!
# Ownership of the numbered copies

The old top occupies one distinguished slot. Each other slot is
one exact copy of the supporting sites for its label.
-/

namespace GI.Abelian.Types.Ownership

variable {I : Type*} {D : I → Type*} {m n : ℕ} (e : (Fin m ⊕ Σ i, D i) ≃ Fin n)

def owner (y : Fin n) : Option I :=
  match e.symm y with
  | .inl _ => none
  | .inr z => some z.1

theorem owner_left (a : Fin m) : owner e (e (.inl a)) = none := by
  rw [owner,e.symm_apply_apply]

theorem owner_right (i : I) (x : D i) : owner e (e (.inr ⟨i,x⟩)) = some i := by
  rw [owner,e.symm_apply_apply]

theorem top_size : Nat.card {y // owner e y = none} = m := by
  let f : Fin m → {y // owner e y = none} := fun a => ⟨_,owner_left e a⟩
  have hi : Function.Injective f :=
    fun _ _ h => Sum.inl.inj (e.injective (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨a|⟨i,x⟩,rfl⟩ := e.surjective y
    · exact ⟨a,Subtype.ext rfl⟩
    rw [owner_right] at hy
    contradiction
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm).trans (Nat.card_fin _)

theorem row_size (i : I) : Nat.card {y // owner e y = some i} = Nat.card (D i) := by
  let f : D i → {y // owner e y = some i} := fun x => ⟨_,owner_right e i x⟩
  have hi : Function.Injective f := fun _ _ h =>
    Sigma.mk.inj (Sum.inr.inj (e.injective (congrArg Subtype.val h))) |>.2 |> eq_of_heq
  have hs : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨a|⟨j,x⟩,rfl⟩ := e.surjective y
    · rw [owner_left] at hy
      contradiction
    rw [owner_right,Option.some.injEq] at hy
    subst j
    exact ⟨x,Subtype.ext rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm

end GI.Abelian.Types.Ownership
