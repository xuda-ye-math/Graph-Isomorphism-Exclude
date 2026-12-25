module

public import GITheory.Position.Alternating
public import GITheory.Group.Simple.Alternating.Natural

@[expose] public section

/-!
# A common five-letter subgroup

A pair of noncommuting three-cycles can be chosen to generate a perfect
subgroup. Its image has support at most five in every alternating
realization of degree at least seven. The ambient simple group need not
come equipped with any particular realization.
-/

namespace GI.Position

universe u v

variable {T : Type u} [Group T]

def Five (V : Subgroup T) : Prop :=
  ∀ (Y : Type v) [Fintype Y] [DecidableEq Y], 7 ≤ Nat.card Y →
    ∀ e : T ≃* alternatingGroup Y, ∃ s : Finset Y, s.card ≤ 5 ∧
      ∀ a ∈ V, (e a).val.support ⊆ s

theorem exists_five [Group.IsPerfect T] [Nontrivial T] :
    ∃ V : Subgroup T, Group.IsPerfect V ∧ V ≠ ⊥ ∧ Five.{u,v} V := by
  by_cases h : ∃ (X : Type v) (_ : Fintype X) (_ : DecidableEq X),
      7 ≤ Nat.card X ∧ Nonempty (T ≃* alternatingGroup X)
  · obtain ⟨X,fx,dx,hx,⟨a⟩⟩ := h
    obtain ⟨g,k,hg,hk,hn,hp⟩ := Alternating.exists_perfect_pair (X := X) (by omega)
    let A := Subgroup.closure ({g,k} : Set (alternatingGroup X))
    have hne : A ≠ ⊥ := by
      intro he
      have hmem : g ∈ A := Subgroup.subset_closure (Set.mem_insert g _)
      rw [he, Subgroup.mem_bot] at hmem
      exact hn (by simp [hmem])
    refine ⟨A.map a.symm.toMonoidHom, perfect_map _ A, ?_, ?_⟩
    · intro he
      exact hne (Subgroup.map_injective a.symm.injective
        (he.trans (Subgroup.map_bot _).symm))
    intro Y fy dy hy e
    let f := a.symm.trans e
    have hxy := Alternating.same_degree (X := X) (Y := Y) (by omega) (by omega) f
    obtain ⟨s,hs,ha⟩ := Alternating.map_pair_support hx hxy f g k hg hk hn
    refine ⟨s,hs,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ha y hy
  · let e : T ≃* (⊤ : Subgroup T) := Subgroup.topEquiv.symm
    have hp : Group.IsPerfect (⊤ : Subgroup T) := perfect_image e.toMonoidHom e.surjective
    refine ⟨⊤,hp,top_ne_bot,?_⟩
    intro Y fy dy hy e
    exact False.elim (h ⟨Y,fy,dy,hy,⟨e⟩⟩)

end GI.Position
