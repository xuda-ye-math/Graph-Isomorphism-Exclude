module

public import GIE.Packing.Classes

@[expose] public section

/-! # A recursive division that charges no new branch for a unary step -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable {A B C S T W X Y Z : Finset V} {x y z : V} {j k t : ℕ}
variable {D E F L M : Finset (Finset V)}

def region (M : Finset (Finset V)) := M.biUnion id

@[simp] theorem mem_region : x ∈ region M ↔ ∃ A ∈ M, x ∈ A := mem_biUnion

theorem inside (a : A ∈ M) : A ⊆ region M :=
  fun _ h => mem_region.mpr ⟨A,a,h⟩

theorem region_mono (s : L ⊆ M) : region L ⊆ region M := by
  intro x hx
  obtain ⟨A,a,b⟩ := mem_region.mp hx
  exact inside (s a) b

structure Network (G : SimpleGraph V) (M : Finset (Finset V)) (t : ℕ) : Prop where
  large : ∀ A ∈ M, t ≤ A.card
  unique : ∀ A ∈ M, ∀ B ∈ M, ∀ x ∈ A, x ∈ B → A = B
  feed : ∀ A ∈ M, ∀ B ∈ M, touches G A B → Spread G.Adj A B

structure Rooted (G : SimpleGraph V) (M D : Finset (Finset V)) (A : Finset V) : Prop where
  base : A ∈ M
  needs : D.Nonempty
  sub : D ⊆ M
  see : ∀ B ∈ D, Connect G M A B

omit [DecidableEq V] in
theorem Network.restrict (v : Network G M t) (e : L ⊆ M) : Network G L t :=
  ⟨fun _ u => v.large _ (e u),fun _ u _ w => v.unique _ (e u) _ (e w),
   fun _ u _ w => v.feed _ (e u) _ (e w)⟩

structure Branch (G : SimpleGraph V) (M D : Finset (Finset V))
    (A B : Finset V) (L : Finset (Finset V)) : Prop where
  sub : L ⊆ M
  omitBase : A ∉ L
  step : touches G A B
  part : Rooted G L (D ∩ L) B
  rest : (D \ L).Nonempty → Rooted G (M \ L) (D \ L) A

theorem Rooted.divide (s : Rooted G M D A) (a : D ≠ {A}) : ∃ B L, Branch G M D A B L := by
  have u : ¬D ⊆ {A} := by
    intro c
    obtain ⟨B,p⟩ := s.needs
    have d : A ∈ D := mem_singleton.mp (c p) ▸ p
    exact a (Subset.antisymm c (singleton_subset_iff.mpr d))
  obtain ⟨T,g,z⟩ := not_subset.mp u
  obtain ⟨B,b,e,r⟩ := first_contact (s.see T g) (fun v => z (mem_singleton.mpr v))
  let L := block G (M.erase A) B
  have w : A ∉ L := fun v => (mem_erase.mp (block_iff.mp v).1).1 rfl
  have hT := block_iff.mpr ⟨mem_erase.mpr ⟨fun v => z (mem_singleton.mpr v),s.sub g⟩,r⟩
  refine ⟨B,L,⟨fun _ h => (mem_erase.mp (block_iff.mp h).1).2,w,e,?_,?_⟩⟩
  · exact ⟨block_iff.mpr ⟨b,.refl⟩,⟨T,mem_inter.mpr ⟨g,hT⟩⟩,inter_subset_right,
      fun _ v => internal (block_iff.mp (mem_inter.mp v).2).2⟩
  · exact fun u => ⟨mem_sdiff.mpr ⟨s.base,w⟩,u,sdiff_subset_sdiff s.sub Subset.rfl,
      fun _ v => remainder (s.see _ (mem_sdiff.mp v).1) (mem_sdiff.mp v).2⟩

end GIE.Packing
