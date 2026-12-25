module

public import GITheory.Vector.Source.Transitive.Minimum
public import GITheory.Group.Simple.HalfBlocks

@[expose] public section

/-!
# Restricting a simultaneous quotient

A projection to any subfamily remains onto. Restricting its source to
a normal subgroup also preserves surjectivity whenever each coordinate
stays onto. The latter assertion uses the diagonal criterion, so repeated
isomorphism types count with their original multiplicities.
-/

namespace GI.Vector.Source

open Simple Function

variable {G : Type*} [Group G] {ι : Type} {T : ι → Type} [∀ i, Group (T i)]

abbrev coord (f : G →* ∀ i, T i) (i : ι) := (Pi.evalMonoidHom T i).comp f

theorem coord_surjective {f : G →* ∀ i, T i} (hf : Surjective f) (i : ι) :
    Surjective (coord f i) := by
  classical
  intro t
  obtain ⟨g,hg⟩ := hf (Function.update (1 : ∀ i, T i) i t)
  exact ⟨g,by change f g i = t; rw [hg,Function.update_self]⟩

def project (f : G →* ∀ i, T i) (P : ι → Prop) : G →* ∀ i : Subtype P, T i.val :=
  MonoidHom.pi (fun i => coord f i.val)

theorem project_surjective {f : G →* ∀ i, T i} (hf : Surjective f) (P : ι → Prop) :
    Surjective (project f P) := by
  classical
  intro t
  obtain ⟨g,hg⟩ := hf (fun i => if h : P i then t ⟨i,h⟩ else 1)
  refine ⟨g,funext fun i => ?_⟩
  change f g i.val = _
  simp [hg,i.property]

theorem le_ker {H : Subgroup G} {f : G →* ∀ i, T i}
    (h : ∀ i, H ≤ (coord f i).ker) : H ≤ f.ker :=
  fun _ hx => MonoidHom.mem_ker.mpr (funext fun i => h i hx)

variable [Fintype ι] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

theorem normal_surjective {f : G →* ∀ i, T i} (hf : Surjective f)
    (N : Subgroup G) [N.Normal] (h : ∀ i, N.map (coord f i) = ⊤) :
    Surjective (f.comp N.subtype) := by
  intro t
  obtain ⟨g,rfl⟩ := hf t
  obtain ⟨x,hx,he⟩ := Simple.lift_diagonal (coord f) Set.univ Set.finite_univ
    (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun i _ => coord_surjective hf i)
    N (fun i _ => h i) _ (OnDiagonals.of_element (coord f) Set.univ g)
  exact ⟨⟨x,hx⟩,funext fun i => he i (Set.mem_univ _)⟩

omit [∀ i, Group.IsPerfect (T i)] in
theorem product_le_card [∀ i, Finite (T i)] [Finite G]
    {f : G →* ∀ i, T i} (hf : Surjective f) :
    ∏ i, minIndex (T i) ≤ Nat.card G := by
  apply le_trans _ (Nat.card_le_card_of_surjective f hf)
  rw [Nat.card_pi]
  exact Finset.prod_le_prod (fun _ _ => minIndex_le_card)

/-- A bound for all simultaneous quotients through this permutation action. -/
def Bound {G X : Type} [Group G] (ρ : RightAction G X) (c : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (f : G →* ∀ i, T i), Surjective f → ρ.toPerm.ker ≤ f.ker →
      ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*c)

/-- Induction hypothesis for transitive actions of smaller degree. -/
def Smaller (n c : ℕ) : Prop :=
  ∀ {G X : Type} [Group G] [Finite G] [Finite X] [Nonempty X] (ρ : RightAction G X),
    ρ.Transitive → Nat.card X < n → Bound ρ c

end GI.Vector.Source
