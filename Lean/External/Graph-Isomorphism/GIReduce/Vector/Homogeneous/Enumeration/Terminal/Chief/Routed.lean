module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Route

@[expose] public section

/-!
# Reading the three kinds of positions in a mixed ambient operator

At a small slot, the result is expressed in its representative's frame.
At a large slot, only the retained atoms act. The line positions stay
fixed pointwise.
-/

noncomputable section

namespace GI.Vector.Coordinates.SlotSplit

open Equiv GI.Vector.Source.Atoms SlotOrbit

variable {S J H F G : Type} [Field F] [Group H] [Group G] [Fintype S] [DecidableEq S]
    {π : H →* Perm S} {W : S ⊕ J → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (M : TensorMotion F W H) (hπ : ∀ g i, M.π g (.inl i) = .inl (π g i))
    (A : SlotSplit π) (O : SlotOrbit A.moving)
    {Ω : A.Big → Type} [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]
    (B : ∀ j, Fin 4 → Finset (Ω j)) (K : ∀ j, Subgroup (Perm (Ω j)))
    (hK : ∀ j, alternatingGroup (Ω j) ≤ K j)
    (D : O.Rep → Subgroup G) (R : ∀ j, Normalized F (D j) (W (.inl (O.embed j).val)))
    (Q : ∀ j, Normalized F (formal (B j) (K j)) (W (.inl j.val)))

abbrev routed :=
  let e := Equiv.refl (S ⊕ J)
  tensor M O (A.place e) (smallAction M A e hπ) (A.moves e) (A.smallEquiv e) (A.smallPlace e)
    B D R (A.pinned e B K hK Q)

abbrev routedMotion := (routed M hπ A O B K hK D R Q).extension

variable (w : (O.table B D).layout.ambient) (v : ∀ i, W i)

theorem routed_big (j : A.Big) :
    (routed M hπ A O B K hK D R Q).extension.move w v (.inl j.val) =
      (Q j).act (A.observeAt B K hK j (readProduct B (O.table B D) w)) (v (.inl j.val)) := by
  rw [Slots.extension_pinned _ _ _ _ (show ¬ ¬ A.large j.val from not_not.mpr j.property)]
  rfl

theorem routed_line (j : J) :
    (routed M hπ A O B K hK D R Q).extension.move w v (.inr j) = v (.inr j) := by
  rw [Slots.extension_pinned _ _ _ _ (fun h => h)]
  rfl

omit [Fintype S] [DecidableEq S] in
private theorem cast_frame (a : A.Small) (j : O.Rep) (e : O.kind a = j) (u : W (.inl a.val)) :
    retype (fun k => W (.inl (O.embed k).val)) e
      (frame M O (fun x => .inl x.val) (fun g x => hπ g x.val) _ a rfl u) =
    frame M O (fun x => .inl x.val) (fun g x => hπ g x.val) j a e u := by
  subst j
  rfl

theorem routed_small (a : A.Small) :
    let L := O.table B D
    frame M O (fun x => .inl x.val) (fun g x => hπ g x.val) _ a rfl
      ((routed M hπ A O B K hK D R Q).extension.move w v (.inl a.val)) =
      (R (O.kind a)).act ⟨L.decodeShift.step w a,L.decodeShift.mem w a⟩
        (frame M O (fun x => .inl x.val) (fun g x => hπ g x.val) _
          (L.sources w a) (L.sources_kind w a) (v (.inl (L.sources w a).val))) := by
  let L := O.table B D
  let T := routed M hπ A O B K hK D R Q
  have he := T.extension_small w v ⟨.inl a.val,a.property⟩
  have hr := L.decodeShift.image_read L.projection R w a (T.read v)
  rw [L.decodedShift] at hr
  refine he.trans (hr.trans ?_)
  let e := Equiv.refl (S ⊕ J)
  have hv := read_frame M O (A.place e) (smallAction M A e hπ) (A.moves e)
    (A.smallEquiv e) (A.smallPlace e) B D R (A.pinned e B K hK Q) v (L.sources w a)
  apply congrArg ((R (O.kind a)).act ⟨L.decodeShift.step w a,L.decodeShift.mem w a⟩)
  exact (congrArg (retype (fun k => W (.inl (O.embed k).val)) (L.sources_kind w a)) hv).trans
    (cast_frame M hπ A O _ _ _ _)

end GI.Vector.Coordinates.SlotSplit

end
