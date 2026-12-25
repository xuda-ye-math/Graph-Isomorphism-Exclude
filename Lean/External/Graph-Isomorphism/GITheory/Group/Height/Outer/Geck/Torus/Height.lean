module

public import GITheory.Group.Height.Outer.Geck.Torus.Recognition
public import GITheory.Group.Height.Outer.Opposite.Permutation

@[expose] public section

/-!
# Outer height from the two families of root groups

The torus characters separate the roots on each side independently.
An automorphism preserving both unipotent groups and the torus thus
permutes all root subgroups. The permutation degree and the derived
length of its kernel give a height bound for every subgroup of the
outer image.
-/

namespace GI.Geck.Bruhat.RootWeights

open GI.Simple GI.Height.OuterBudget GI.Height.OuterBudget.Opposite

section Recognition

variable {G I : Type*} [Group G] {H U V : Subgroup G} {X : I → Subgroup G}
    {F : I → Type*} [∀ i, Field (F i)] {A : Subgroup (MulAut G)}
    (w : RootWeights H X F) (P : I → Prop)

theorem permutes_of_sides
    (hp : (w.reindex (fun i : {i // P i} => i.val)).Separated)
    (hn : (w.reindex (fun i : {i // ¬ P i} => i.val)).Separated)
    (cu : (w.reindex (fun i : {i // P i} => i.val)).Coordinates U)
    (cv : (w.reindex (fun i : {i // ¬ P i} => i.val)).Coordinates V)
    (hu : ∀ a : A, U.map a.val.toMonoidHom = U)
    (hv : ∀ a : A, V.map a.val.toMonoidHom = V)
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H) :
    PermutesRoots A X := by
  intro a i
  by_cases hi : P i
  · obtain ⟨j,hj⟩ := cu.permutes hu ht hp a ⟨i,hi⟩
    exact ⟨j.val,hj⟩
  obtain ⟨j,hj⟩ := cv.permutes hv ht hn a ⟨i,hi⟩
  exact ⟨j.val,hj⟩

end Recognition

variable {G : Type} {I : Type*} [Group G] [Finite G] [Finite I]
    {H U V : Subgroup G} {X : I → Subgroup G} {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, Finite (F i)] {A : Subgroup (MulAut G)}
    (w : RootWeights H X F)

theorem low_of_permutation (p : PermutesRoots A X)
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H) (hs : w.Squares)
    (gen : (⨆ i, X i) = ⊤) (q : A →* Outer G) (hq : Function.Surjective q)
    (hc : Nat.card I ≤ 240) : Low G :=
  low_of_permutation_surjective A q hq p.permutation (w.kernel_metabelian p ht hs gen)
    ((Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := X))).trans hc)

variable (P : I → Prop) (hs : w.Squares)
    (hp : (w.reindex (fun i : {i // P i} => i.val)).Separated)
    (hn : (w.reindex (fun i : {i // ¬ P i} => i.val)).Separated)
    (cu : (w.reindex (fun i : {i // P i} => i.val)).Coordinates U)
    (cv : (w.reindex (fun i : {i // ¬ P i} => i.val)).Coordinates V)
    (gen : (⨆ i, X i) = ⊤)

include hs hp hn cu cv gen

theorem low_of_sides
    (hu : ∀ a : A, U.map a.val.toMonoidHom = U)
    (hv : ∀ a : A, V.map a.val.toMonoidHom = V)
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H)
    (q : A →* Outer G) (hq : Function.Surjective q) (hc : Nat.card I ≤ 240) : Low G :=
  w.low_of_permutation (w.permutes_of_sides P hp hn cu cv hu hv ht) ht hs gen q hq hc

theorem low_pair
    (hv : ∀ a : pair U H, V.map a.val.toMonoidHom = V)
    (hq : Function.Surjective (project U H)) (hc : Nat.card I ≤ 240) : Low G :=
  w.low_of_sides P hs hp hn cu cv gen (fun a => ((mem_pair U H _).mp a.property).1) hv
    (fun a => ((mem_pair U H _).mp a.property).2) (project U H) hq hc

theorem low_opposites
    (ht : ∀ a : pair U V, H.map a.val.toMonoidHom = H)
    (hq : Function.Surjective (project U V)) (hc : Nat.card I ≤ 240) : Low G :=
  w.low_of_sides P hs hp hn cu cv gen (fun a => ((mem_pair U V _).mp a.property).1)
    (fun a => ((mem_pair U V _).mp a.property).2) ht (project U V) hq hc

end GI.Geck.Bruhat.RootWeights
