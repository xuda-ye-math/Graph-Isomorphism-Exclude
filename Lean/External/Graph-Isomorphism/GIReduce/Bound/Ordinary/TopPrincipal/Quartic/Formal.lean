module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Plan
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Full
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Checks
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Basis

@[expose] public section

/-!
# The local formal product on the entire label stabilizer

Only the moving positions have rows. The remaining coordinates are
lines, so omitting them changes the action by a scalar. Local rosters
and a list of positions suffice to present the whole formal product.
-/

noncomputable section

namespace GI.Vector.Coordinates.SlotOrbit.Full

open Equiv Module GI.Vector.Source.Atoms GI.Position.Batches.Mixed
open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open scoped TensorProduct

def rows (S : Type) : S ≃ S ⊕ (Σ b, LetterType empty b) where
  toFun := Sum.inl
  invFun := Sum.elim id (fun t => Empty.elim t.1.1)
  left_inv _ := rfl
  right_inv := by
    rintro (s | ⟨⟨j,_⟩,_⟩)
    · rfl
    · exact Empty.elim j

variable {p d ℓ n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F I S G : Type} [Field F] [Fintype I] [Fintype S] [DecidableEq S]
    {W : I → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module F (W x)]
    (A : C.Action i F (⨂[F] x, W x))
    (M : TensorMotion F W (C.labels.stabilizer i))
    (hA : ∀ g, ∃ b : Fˣ, ∀ v, A.ρ.act g v = (b : F) • M.operator g v)
    {π : C.labels.stabilizer i →* Perm S} (O : SlotOrbit π) (ι : S → I)
    (hπ : ∀ g x, M.π g (ι x) = ι (π g x))
    (small : I → Prop) [DecidablePred small] (e : Subtype small ≃ S)
    (he : ∀ x : Subtype small, ι (e x) = x.val)
    (line : ∀ x, ¬small x → W x ≃ₗ[F] F)
    (s : List (C.labels.stabilizer i)) (hs : listGroup s = ⊤)
    (basis : Basis (Fin n) F (⨂[F] x, W x))

def formal [Group G] (groups : O.Rep → Subgroup G)
    (q : ∀ j, Fix π (O.embed j) →* groups j)
    (R : ∀ j, Normalized F (groups j) (W (ι (O.embed j))))
    (hr : Stationary M O ι q R) (r : Chart.Action.RosterData (layout O groups) ℓ) :
    A.Formal ⊤ (layout O groups) ℓ where
  toRosterData := r
  map := (image O groups q).comp (⊤ : Subgroup (C.labels.stabilizer i)).subtype
  gens := asMembers _ s hs
  generated := asMembers_generated _ _ _
  model := (action M O ι hπ small e he groups R).extension.projective
  one := (action M O ι hπ small e he groups R).extension.operator_one
  disjoint _ _ hd _ hg _ _ hh _ := commute M O ι hπ small e he groups R hd hg hh
  factor k := by
    obtain ⟨b,hb⟩ := hA k.val
    obtain ⟨c,hc⟩ := factor M O ι hπ small e he groups q R line hr k.val
    refine ⟨(b*c)⁻¹,fun v => ?_⟩
    rw [hb,hc,← mul_smul,← Units.val_mul,← mul_smul,← Units.val_mul,mul_assoc,inv_mul_cancel,
      Units.val_one,one_smul]
    rfl
  n := n
  basis := basis

def localModel (xs : List S) (hxs : ∀ x, x ∈ xs) (hnd : xs.Nodup)
    (hsize : 2 ^ Fintype.card S ≤ N.action.weight)
    {H : O.Rep → Type} [∀ j, Group (H j)] [∀ j, Finite (H j)] [∀ j, DecidableEq (H j)]
    (q : ∀ j, Fix π (O.embed j) →* H j)
    (R : ∀ j, Normalized F (H j) (W (ι (O.embed j))))
    (hr : Stationary M O ι q R)
    (roster : ∀ j, List (H j)) (full : ∀ j a, a ∈ roster j)
    (ht : ∀ j, Nat.card (H j) ≤ 2 ^ ℓ) : A.LocalModel ℓ := by
  let groups := LocalProduct.groups H
  let r := (O.table empty groups).roster ℓ (xs.map (rows S))
    (fun x => List.mem_map.mpr ⟨_,hxs _,(rows S).apply_symm_apply x⟩)
    (hnd.map (rows S).injective) (LocalProduct.localList H roster)
    (LocalProduct.localList_full H roster full)
    (fun x => (LocalProduct.size H _).le.trans (ht _))
  refine
    { G := ∀ j, H j
      X := S ⊕ (Σ b, LetterType empty b)
      colors := O.Rep ⊕ Key empty
      layout := layout O groups
      localOnly := ?_
      positions := ?_
      formal := formal A M hA O ι hπ small e he line s hs basis groups
        (fun j => (LocalProduct.iso H j).toMonoidHom.comp (q j))
        (LocalProduct.action H R) hr.product r }
  · rintro (j | ⟨j,_⟩)
    · rfl
    · exact Empty.elim j
  · rwa [← Fintype.card_congr (rows S)]

end GI.Vector.Coordinates.SlotOrbit.Full
