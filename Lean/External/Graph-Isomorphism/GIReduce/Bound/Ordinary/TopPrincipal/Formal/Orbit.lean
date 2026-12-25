module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Retained
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Stationary
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Read

@[expose] public section

/-!
# The moving slots of a fixed coordinate

Use the actual slot orbits as types. The representative maps act on
the other quotient spaces via the saved transporters. The output is
the small-slot comparison used in the global extension theorem.
-/

noncomputable section

namespace GI.Vector.Coordinates.SlotOrbit

open Equiv GI.Vector.Source.Atoms

variable {F H I S G Z : Type} [Field F] [Group H] [Group G] [Fintype S] [DecidableEq S]
    {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (M : TensorMotion F W H) {π : H →* Perm S} (O : SlotOrbit π) (ι : S → I)
    (hπ : ∀ g x, M.π g (ι x) = ι (π g x))
    (small : I → Prop) [DecidablePred small] (e : Subtype small ≃ S)
    (he : ∀ x : Subtype small, ι (e x) = x.val)

def pull {x y z : I} (h : x = y) (a : W x ≃ₗ[F] W z) :
    W y ≃ₗ[F] W z := by
  subst y
  exact a

private theorem pull_apply {x y z : I} (h : x = y) (a : W x ≃ₗ[F] W z) (v : ∀ i, W i) :
    pull h a (v y) = a (v x) := by
  subst y
  rfl

def frames (x : Subtype small) :
    W x.val ≃ₗ[F] W (ι (O.embed (O.kind (e x)))) :=
  pull (he x) (frame M O ι hπ _ (e x) rfl)

variable [Fintype Z] [DecidableEq Z] {Ω : Z → Type}
    [∀ z, DecidableEq (Ω z)] [∀ z, Fintype (Ω z)] (B : ∀ z, Fin 4 → Finset (Ω z))
    (groups : O.Rep → Subgroup G)
    (q : ∀ j, Fix π (O.embed j) →* groups j)
    (R : ∀ j, Normalized F (groups j) (W (ι (O.embed j))))
    (Q : ∀ x, ¬small x → Normalized F (∀ z, Product (B z)) (W x))

abbrev table := mixed B O.kind groups

def shift : (O.table B groups).Shift H :=
  Transitions.shift (O.table B groups) O.transitions q

def tensor : Slots F (O.table B groups).layout W :=
  mixedSlots B (O.table B groups) R small e (frames M O ι hπ small e he) Q

theorem read_frame (v : ∀ i, W i) (s : S) :
    (tensor M O ι hπ small e he B groups R Q).read v ((O.table B groups).slotEquiv.symm s) =
      frame M O ι hπ _ s rfl (v (ι s)) := by
  obtain ⟨x,rfl⟩ := e.surjective s
  let T := tensor M O ι hπ small e he B groups R Q
  have h := TensorMotion.sectionAt_e T.rows T.frame (fun y => v y.val) x
  exact h.trans (pull_apply (he x) (frame M O ι hπ _ (e x) rfl) v)

omit [Fintype S] [DecidableEq S] in
private theorem retype_frame (s : S) (v : W (ι s)) (j : O.Rep) (h : O.kind s = j) :
    retype (fun k => W (ι (O.embed k))) h (frame M O ι hπ _ s rfl v) =
      frame M O ι hπ _ s h v := by
  subst j
  rfl

variable (K : Subgroup H) (a : ∀ b, K →* alternatingGroup (LetterType B b))

theorem moving (hr : Stationary M O ι q R) (g : K) (x : Subtype small) :
    let T := tensor M O ι hπ small e he B groups R Q
    let r := (O.shift B groups q).restrict K.subtype
    ∃ c : Fˣ, ∀ v, T.frame x (M.move g.val v x.val) =
      (c : F) • ((O.table B groups).layout.smallMotion T.localAction).move
        (r.actual a g) (T.read v) (T.rows x) := by
  let T := tensor M O ι hπ small e he B groups R Q
  let r := (O.shift B groups q).restrict K.subtype
  obtain ⟨c,hc⟩ := transition_factor M O ι hπ q R hr g.val (e x)
  refine ⟨c,fun v => ?_⟩
  have ht : T.frame x (M.move g.val v x.val) =
      frame M O ι hπ _ (e x) rfl (M.move g.val v (ι (e x))) :=
    pull_apply (he x) _ (M.move g.val v)
  have hm := r.image_read a R g (e x) (T.read v)
  rw [ht,hc]
  apply congrArg (fun y => (c : F) • y)
  refine Eq.trans ?_ hm.symm
  have hv := read_frame M O ι hπ small e he B groups R Q v (π g.val (e x))
  change _ = (R (O.kind (e x))).act (q _ (O.transitions.step _ g.val (e x) rfl))
    (retype (fun k => W (ι (O.embed k))) (O.kind_stable g.val (e x)) _)
  apply congrArg ((R (O.kind (e x))).act (q _ (O.transitions.step _ g.val (e x) rfl)))
  exact ((congrArg (retype (fun k => W (ι (O.embed k))) (O.kind_stable g.val (e x))) hv).trans
    (retype_frame M O ι hπ _ _ _ _)).symm

end GI.Vector.Coordinates.SlotOrbit
