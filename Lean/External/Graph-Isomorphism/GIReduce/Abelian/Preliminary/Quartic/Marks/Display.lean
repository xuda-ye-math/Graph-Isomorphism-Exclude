module

public import GIReduce.Abelian.Preliminary.Quartic.Marks.Power
public import GIReduce.Bound.Height.Rows.Size

@[expose] public section

/-!
# A small faithful display for the automorphisms of a simple power

Use the row alphabet on each factor. Large alternating groups use
their natural letters, including the action of outer automorphisms.
All other factors are represented by a numbered list of elements.
-/

namespace GI.Abelian.Heavy.Marks

open GI.Simple GI.Faithful.Rows Function

variable {I T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {d a : ℕ}

theorem letters (ord : ExceptionalOrder.{0} d a) (h : EmbedsSym d T) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (Scales.mk d).P ^ (33 + a) ∧
      ∃ ρ : MulAut T →* Equiv.Perm (Fin n), Injective ρ := by
  classical
  obtain ⟨φ,hφ⟩ := h
  let D : Service.Domain T (Fin d) :=
    ⟨RightAction.ofPerm φ, by rw [RightAction.toPerm_ofPerm]; exact hφ,
      List.finRange d, List.mem_finRange, List.nodup_finRange _⟩
  obtain ⟨s,hs,_⟩ := log_generators
    (Nat.le_pow_clog (by decide : 1 < 2) (Nat.card T))
  let z := Alphabet.compute s hs D
  refine ⟨_,z.positive,?_,z.perm,z.faithful⟩
  simpa only [sparseExponent,mul_zero,add_zero] using z.size ord ⟨φ,hφ⟩

theorem display [Finite I] (ord : ExceptionalOrder.{0} d a) (h : EmbedsSym d T) :
    ∃ s ≤ Nat.card I * (Scales.mk d).P ^ (33 + a),
      ∃ ρ : MulAut (I → T) →* Equiv.Perm (Fin s), Injective ρ := by
  obtain ⟨n,hn,hb,ρ,hρ⟩ := letters ord h
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let e := Finite.equivFin (I × Fin n)
  refine ⟨_,?_,e.permCongrHom.toMonoidHom.comp (action ρ),?_⟩
  · rw [Nat.card_prod,Nat.card_fin]
    exact Nat.mul_le_mul_left _ hb
  exact e.permCongrHom.injective.comp (faithful ρ hρ)

end GI.Abelian.Heavy.Marks
