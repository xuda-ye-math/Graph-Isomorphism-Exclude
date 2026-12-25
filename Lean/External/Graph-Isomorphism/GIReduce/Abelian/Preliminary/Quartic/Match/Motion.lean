module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Transport
public import GIReduce.Abelian.Preliminary.Quartic.Marks.Action

@[expose] public section

/-!
# A small representation of the joint quotient

The top component is retained. The second component acts on one
disjoint set of marks per row. Its pointwise kernel in each row of
the top kernel is exactly the required centralizer.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match

open Subgroup Function GI.Faithful

variable {G Q I : Type} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    {d a k w : ℕ} {u : I ≃ Fin k}

structure Motion (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (E : ∀ i, Subgroup (K i))
    (u : I ≃ Fin k) (w : ℕ) where
  rows : Q →* Perm k
  marks : G →* Perm (k*w)
  moves : ∀ g z, Wreath.disjointOwner u w (marks g z) = rows (π g) (Wreath.disjointOwner u w z)
  silent : ∀ (x : π.ker) i, (∀ z, Wreath.disjointOwner u w z = u i → marks x.val z = z) ↔
    e x i ∈ centralizer (E i : Set (K i))

namespace Motion

variable (D : Motion π e E u w)

abbrev image := π.prod D.marks

theorem fixed (x : π.ker) :
    D.marks x.val = 1 ↔ ∀ i, e x i ∈ centralizer (E i : Set (K i)) := by
  constructor
  · exact fun h i => (D.silent x i).mp fun _ _ => by rw [h,Equiv.Perm.one_apply]
  intro h
  refine Equiv.ext fun z => ?_
  obtain ⟨i,hi⟩ := u.surjective (Wreath.disjointOwner u w z)
  exact (D.silent x i).mpr (h i) z hi.symm

theorem kernel [(product π e E).Normal] : D.image.ker = (joint π e E).ker := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  by_cases hx : π x = 1
  · rw [joint_iff π e E (⟨x,hx⟩ : π.ker), ← D.fixed]
    exact Prod.ext_iff.trans (and_iff_right hx)
  exact iff_of_false (fun h => hx (congrArg Prod.fst h)) (fun h => hx (congrArg Prod.fst h))

theorem row_size (u : I ≃ Fin k) (w : ℕ) (i : Fin k) :
    Nat.card {z : Fin (k*w) // Wreath.disjointOwner u w z = i} ≤ w := by
  let f := (Wreath.blockLetters u w).symm
  suffices h : Injective (fun z : {z : Fin (k*w) // Wreath.disjointOwner u w z = i} =>
      (f z.val).2) by simpa using Nat.card_le_card_of_injective _ h
  intro x y h
  exact Subtype.ext (f.injective (Prod.ext (u.injective (x.property.trans y.property.symm)) h))

theorem available [∀ i, Finite (K i)] [∀ i, (E i).Normal] (m : Moves π e)
    (hp : Surjective π) (ha : ∀ i, Heavy.Accept (E i))
    (hg : GammaHat d G) (ord : Simple.ExceptionalOrder.{0} d a)
    (δ : I) (ht : Nontrivial (K δ)) (l : ∀ i, Nonempty (K i ≃* K δ)) (u : I ≃ Fin k) :
    ∃ w ≤ (Nat.clog 2 (Nat.card (K δ)) + 1) * (Scales.mk d).P ^ (33 + a),
      Nonempty (Motion π e E u w) := by
  classical
  let f := (Pi.evalMonoidHom K δ).comp e.toMonoidHom
  have hf : Surjective f := fun t => ⟨e.symm (Pi.mulSingle δ t),by simp [f]⟩
  obtain ⟨w,hw,ρ,hρ⟩ := (ha δ).marks ord (GammaHat.of_surjective f hf (hg.subgroup π.ker))
  let M : Common π e (K δ) := ⟨m,fun i => (l i).some,ht⟩
  refine ⟨w,hw,⟨M.indices hp u,M.letters ρ u,M.owner_action hp ρ u,fun x i => ?_⟩⟩
  rw [M.letters_fixed,hρ,← Direct.transport (ha i) (ha δ) (M.coord i)]
  constructor
  · rintro ⟨y,hy,hh⟩
    have h : y = e x i := (M.coord i).injective hh
    exact h ▸ hy
  exact fun h => ⟨_,h,rfl⟩

end Motion
end GI.Abelian.Preliminary.Match
