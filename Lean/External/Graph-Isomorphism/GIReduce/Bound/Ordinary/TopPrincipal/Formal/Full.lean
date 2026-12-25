module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Orbit

@[expose] public section

/-!
# The full product before restricting large slots

Take all nonabelian slots as moving rows and retain no separate
letters. No order bound and no list of the formal groups is needed.
Actual orbits refine the types, so each type is represented by one
stationary quotient. The full wreath product on these types acts
projectively and its disjoint lifts commute.
-/

noncomputable section

namespace GI.Vector.Coordinates.SlotOrbit.Full

open Equiv GI.Vector.Source.Atoms GI.Position.Batches.Mixed
open scoped TensorProduct

abbrev empty : Empty → Fin 4 → Finset Unit := fun _ _ => ∅

variable {F H I S G : Type} [Field F] [Group H] [Group G] [Fintype S] [DecidableEq S]
    {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (M : TensorMotion F W H) {π : H →* Perm S} (O : SlotOrbit π) (ι : S → I)
    (hπ : ∀ g x, M.π g (ι x) = ι (π g x))
    (small : I → Prop) [DecidablePred small] (e : Subtype small ≃ S)
    (he : ∀ x : Subtype small, ι (e x) = x.val)
    (groups : O.Rep → Subgroup G) (q : ∀ j, Fix π (O.embed j) →* groups j)
    (R : ∀ j, Normalized F (groups j) (W (ι (O.embed j))))

abbrev layout := (O.table empty groups).layout

abbrev image : H →* (layout O groups).ambient :=
  (O.shift empty groups q).actual (fun _ => 1)

abbrev action : Slots F (layout O groups) W :=
  tensor M O ι hπ small e he empty groups R (fun _ _ => Normalized.trivial _ _ _)

omit [Fintype S] [DecidableEq S] [DecidablePred small] in
include hπ he in
private theorem line_stable (g : H) (x : I) (hx : ¬small x) :
    ¬small (M.π g x) := by
  intro h
  let s := e ⟨M.π g x,h⟩
  have hs := he ⟨M.π g x,h⟩
  have ht := hπ g ((π g).symm s)
  rw [Equiv.apply_symm_apply,show ι s = M.π g x from hs] at ht
  have hi := he (e.symm ((π g).symm s))
  rw [Equiv.apply_symm_apply,(M.π g).injective ht] at hi
  exact hx (hi.symm ▸ (e.symm ((π g).symm s)).property)

theorem localOnly (g : (layout O groups).ambient) : (layout O groups).LocalOnly g := by
  rintro (x | ⟨⟨j,_⟩,_⟩) hx
  · contradiction
  · exact Empty.elim j

theorem commute {J K : Finset (S ⊕ (Σ b, LetterType empty b))} (hd : Disjoint J K)
    {g h : (layout O groups).ambient} (hg : g ∈ (layout O groups).batch J)
    (hh : h ∈ (layout O groups).batch K) (v : ⨂[F] i, W i) :
    let T := (action M O ι hπ small e he groups R).extension
    T.operator g (T.operator h v) = T.operator h (T.operator g v) :=
  (action M O ι hπ small e he groups R).disjoint hd hg (localOnly O groups g) hh
    (localOnly O groups h) v

variable [Fintype I]

theorem factor (line : ∀ x, ¬small x → W x ≃ₗ[F] F)
    (hr : Stationary M O ι q R) (g : H) :
    ∃ c : Fˣ, ∀ v, M.operator g v =
      (c : F) • (action M O ι hπ small e he groups R).extension.operator (image O groups q g) v := by
  let T := action M O ι hπ small e he groups R
  apply T.factor (fun x => ¬small x) line (fun _ h => h) _ (M.π g) (M.lift g)
  refine ⟨line_stable M ι hπ small e he g,?_,fun _ hx h => (h hx).elim⟩
  exact moving M O ι hπ small e he empty groups q R (fun _ _ => Normalized.trivial _ _ _)
    ⊤ (fun _ => 1) hr ⟨g,trivial⟩

end GI.Vector.Coordinates.SlotOrbit.Full
