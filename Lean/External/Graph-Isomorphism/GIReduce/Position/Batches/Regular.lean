module

public import GITheory.Position.Wreath
public import GIReduce.Position.Batches.Kernel

@[expose] public section

/-!
# Anchors in the regular wreath action

On the regular local domains it suffices to fix the identity point in
each outside position. The entire action is faithful whenever the input
map is injective. The same domain can serve every support test.
-/

namespace GI.Position.Batches

open WreathAction

universe u v

variable {S : Type u} {G X : Type v} [Group S] [Group G] (f : S →* Wreath G X)

def regular (G : Type*) [Group G] : RightAction G G where
  act x g := x*g
  act_one := mul_one
  act_mul x g h := (mul_assoc x g h).symm

def domains : RightAction S (X × G) := (Wreath.action X (regular G)).comap f

def anchor (G : Type*) [Group G] (x : X) : X × G := (x,1)

theorem anchor_apply (x : X) (s : S) :
    (domains f).act (anchor G x) s = ((f s).outer⁻¹ x, (f s).base x) :=
  Prod.ext rfl (one_mul _)

theorem regular_idle (x : X) : (slots f).idle x = (domains f).stabilizer (anchor G x) := by
  ext g
  change g ∈ idle f x ↔ _
  rw [idle_iff, RightAction.mem_stabilizer, anchor_apply, Prod.mk.injEq,
    Equiv.Perm.inv_eq_iff_eq]
  exact and_congr_left' eq_comm

theorem domains_faithful (hf : Function.Injective f) :
    Function.Injective (domains f).toPerm := by
  intro a b he
  have ha (x : X) := congrArg (fun p : Equiv.Perm (X × G) => p⁻¹ (anchor G x)) he
  simp only [RightAction.inv_toPerm_apply, anchor_apply, Prod.mk.injEq] at ha
  exact hf (Wreath.ext (funext fun x => (ha x).2) (inv_inj.mp (Equiv.Perm.ext fun x => (ha x).1)))

variable [Fintype X] [Fintype G] [DecidableEq X] [DecidableEq G] [DecidableEq S]
  (xs : List X) (gs : List G) (t : ℕ) (s : List S)

def supportGenerators : List S :=
  kernelList xs t (domains f) (anchor G) s (xs ×ˢ gs)

variable (hf : Function.Injective f) (hx : ∀ x, x ∈ xs) (hg : ∀ g, g ∈ gs)

include hf hx hg

theorem supportGenerators_correct (hs : listGroup s = ⊤) :
    listGroup (supportGenerators f xs gs t s) = (slots f).kernel t :=
  kernelList_correct xs t (domains f) _ s (xs ×ˢ gs) (slots f) (regular_idle f) hx
    (domains_faithful f hf) hs (fun p => List.mem_product.mpr ⟨hx p.1,hg p.2⟩)

theorem supportGenerators_length : (supportGenerators f xs gs t s).length ≤
    (Fintype.card X * Fintype.card G)^2 := by
  rw [pow_two, ← Fintype.card_prod]
  exact kernelList_length xs t (domains f) _ s (xs ×ˢ gs) (domains_faithful f hf)
    (fun p => List.mem_product.mpr ⟨hx p.1,hg p.2⟩)

end GI.Position.Batches
