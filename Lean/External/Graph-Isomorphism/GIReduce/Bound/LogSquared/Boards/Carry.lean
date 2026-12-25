module

public import GIReduce.Bound.LogSquared.Boards.Keep

@[expose] public section

/-!
# Transporting a nonidentity singleton between board positions
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

variable (S : System F H) (a : Slot F) (h : letters (Atom a) < 9) (x : Atom a)

def Travels (g : H) (b : Slot F) : Prop :=
  ∃ e : Atom a ≃* Atom b, ∀ k : letters (Atom b) < 9,
    marks S g (single a h x) = single b k (e x)

theorem travels (g : H) (b : Slot F) (hb : slots S g a = b) :
    Travels S a h x g b := by
  subst b
  refine ⟨iso S g a,fun k => ?_⟩
  unfold single
  change atSlot (slots S g a) ((alpha a).transport _ (iso S g a) _) = _
  apply congrArg (atSlot (slots S g a))
  apply (alpha (slots S g a)).nodup.injective_get
  dsimp only [atSlot]
  erw [Alphabet.transported,Alphabet.at_lookup,Alphabet.at_lookup,Finset.map_singleton]
  rfl

theorem fixed (g : H) (ha : slots S g a = a) :
    ∃ e : MulAut (Atom a), marks S g (single a h x) = single a h (e x) := by
  obtain ⟨e,he⟩ := travels S a h x g a ha
  exact ⟨e,he h⟩

variable [DecidableEq I]

theorem anchored : anchor S (anchor S a) = anchor S a := by
  obtain ⟨g,hg⟩ := reaches S a
  exact (stable S (anchor S a) g).symm.trans (by rw [hg])

theorem seed_kept :
    Keep S (seed (anchor S a) ((letters_anchor S a).trans_lt h)) := by
  unfold Keep
  rw [show place (seed (anchor S a) ((letters_anchor S a).trans_lt h)) = anchor S a from rfl,
    anchored]
  exact fun _ => ⟨1,by rw [map_one,Equiv.Perm.one_apply]⟩

theorem has_single : ∃ z : Atom a, z ≠ 1 ∧ Keep S (single a h z) := by
  let r := anchor S a
  have hr := (letters_anchor S a).trans_lt h
  obtain ⟨g,hg⟩ := reaches S a
  obtain ⟨e,he⟩ := travels S r hr (tag r hr) g a hg
  refine ⟨e (tag r hr),fun eq => nontrivial r hr (e.injective (eq.trans (map_one e).symm)),?_⟩
  rw [← he h]
  exact forward S _ g (seed_kept S a h)

end GI.LogSquared.Boards
end
