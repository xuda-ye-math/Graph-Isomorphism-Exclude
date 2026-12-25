module

public import GIReduce.LogSquared.Positions.TreePassiveIndexCost

@[expose] public section

/-!
# Small nonabelian simple sections persist through the operations on passive images
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Vector.Source Subgroup Function
variable {G Q : Type} [Group G] [Group Q] {b : ℕ}

def Small (b : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (T : Type) [Group T] [IsSimpleGroup T] [Group.IsPerfect T], IsSection G T → Nat.card T ≤ 2^b

theorem Small.of_order [Finite G] (h : Nat.card G ≤ 2^b) : Small b G := by
  rintro T _ _ _ ⟨K,f,hf⟩
  exact (Nat.card_le_card_of_surjective f hf).trans (K.card_le_card_group.trans h)

theorem Small.of_solvable [Group.IsSolvable G] : Small b G := by
  rintro T _ _ _ ⟨K,f,hf⟩
  exact (Group.IsPerfect.not_isSolvable T (Group.isSolvable_of_surjective hf)).elim

theorem Small.section_of (h : Small b G) (hs : IsSection G Q) : Small b Q :=
  fun T _ _ _ hn => h T (hs.trans hn)

theorem Small.subgroup (h : Small b G) (L : Subgroup G) : Small b L :=
  fun T _ _ _ hn => h T (hn.along_injective L.subtype L.subtype_injective)

theorem Small.extension (f : G →* Q) (hk : Small b f.ker) (hq : Small b Q) : Small b G :=
  fun T _ _ _ ht => (ht.simple_extension f).elim (hk T) (hq T)

theorem Small.pi {J : Type} [Finite J] {T : J → Type} [∀ i, Group (T i)]
    (h : ∀ i, Small b (T i)) : Small b (∀ i, T i) := by
  intro S _ _ _ hs
  obtain ⟨i,_,hi⟩ := IsSection.simple_family Set.univ Set.finite_univ (Pi.evalMonoidHom T)
    (fun _ _ he => funext fun i => he i (Set.mem_univ i)) hs
  exact h i S hi

theorem Small.prod (h : Small b G) (k : Small b Q) : Small b (G × Q) := by
  apply Small.extension (MonoidHom.fst G Q) _ h
  let f := (MonoidHom.snd G Q).comp (MonoidHom.fst G Q).ker.subtype
  have hi : Injective f := by
    intro x y he
    exact Subtype.ext (Prod.ext ((MonoidHom.mem_ker.mp x.property).trans
      (MonoidHom.mem_ker.mp y.property).symm) he)
  exact fun T _ _ _ ht => k T (ht.along_injective f hi)

end Passive

end Mixed
end GI.LogSquared.Positions
end

