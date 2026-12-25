module

public import GIMachine.First.Atom.General.Paired
public import GIMachine.First.Atom.Pointwise.Domain
public import GITheory.Bound.Intersection.ComputedLifts
public import GIReduce.Bound.Intersection.Encoding

@[expose] public section

/-!
# Restricted kernels and preimages in numbered groups

The source and target lists use the same generator positions. The
pointwise stabilizer and the paired sift use the original finite
ranges, with the target points first in both bases.
-/

noncomputable section

namespace GI.RAM.ShortRead.Pullback

open Formula First GI.Faithful

section View

variable {G : Type} [Group G] {m : ℕ} (u : G →* Perm m) (hu : Function.Injective u)

def numbered : Atom.View where
  G := G
  eqG := Classical.typeDecidableEq _
  X := Fin m
  D :=
    { ρ := RightAction.ofPerm u
      faithful := by rw [RightAction.toPerm_ofPerm]; exact hu
      points := List.finRange m
      covers := List.mem_finRange
      nodup := List.nodup_finRange _ }
  n := m
  e := Equiv.refl _
  order := by simp

theorem numbered_act : (numbered u hu).act = u := by
  change (Equiv.refl (Fin m)).permCongrHom.toMonoidHom.comp (RightAction.ofPerm u).toPerm = _
  rw [RightAction.toPerm_ofPerm]
  rfl

end View

variable {α : Type} {Γ : Context α}
    {G H : α → Type} [∀ a, Group (G a)] [∀ a, Group (H a)]
    {m n : α → ℕ} (u : ∀ a, G a →* Perm (m a)) (v : ∀ a, H a →* Perm (n a))
    (hu : ∀ a, Function.Injective (u a)) (hv : ∀ a, Function.Injective (v a))
    (f : ∀ a, G a →* H a) (s : ∀ a, List (G a))
    (hm : Num Γ m) (hn : Num Γ n)
    (hsrc : Image.PermList Γ (fun a => (s a).map (u a)))
    (htgt : Image.PermList Γ (fun a => (s a).map ((v a).comp (f a))))

include hu hv hm hn hsrc htgt

theorem preimage (y : ∀ a, H a) (hy : Scan.Table Γ (fun a => v a (y a))) :
    Scan.Table Γ (fun a => u a (Lifts.preimage (u a) (v a) (f a) (s a) (y a))) := by
  let V := fun a => numbered (u a) (hu a)
  let W := fun a => numbered (v a) (hv a)
  have hs : Image.PermList Γ (fun a => (s a).map (V a).act) :=
    Word.congr hsrc fun a => congrArg (Codec.permutation _).list.put
      (congrArg (fun z : G a →* Perm (m a) => (s a).map z) (numbered_act (u a) (hu a)).symm)
  have ht : Image.PermList Γ (fun a => (s a).map ((W a).act.comp (f a))) :=
    Word.congr htgt fun a => congrArg (Codec.permutation _).list.put
      (congrArg (fun z : H a →* Perm (n a) => (s a).map (z.comp (f a)))
        (numbered_act (v a) (hv a)).symm)
  have hz : Scan.Table Γ (fun a => (W a).act (y a)) :=
    Word.congr hy fun a => congrArg (Codec.permutation _).put
      (congrArg (fun z : H a →* Perm (n a) => z (y a)) (numbered_act (v a) (hv a)).symm)
  apply Word.congr (Atom.General.Paired.lift V W f s y hm hn hs ht hz)
  intro a
  exact congrArg (Codec.permutation _).put (congrArg
    (fun z : G a →* Perm (m a) => z (Lifts.preimage (u a) (v a) (f a) (s a) (y a)))
    (numbered_act (u a) (hu a)))

theorem kernelList :
    Image.PermList Γ (fun a =>
      (Lifts.compute (u a) (v a) (hu a) (hv a) (f a) (s a)).kernel.map (u a)) := by
  let V := fun a => numbered (u a) (hu a)
  let σ := fun a => RightAction.ofPerm ((v a).comp (f a))
  let e := fun a => Equiv.refl (Fin (n a))
  have hs : Image.PermList Γ (fun a => (s a).map (V a).act) :=
    Word.congr hsrc fun a => congrArg (Codec.permutation _).list.put
      (congrArg (fun z : G a →* Perm (m a) => (s a).map z) (numbered_act (u a) (hu a)).symm)
  have ht : Image.PermList Γ
      (fun a => (s a).map ((e a).permCongrHom.toMonoidHom.comp (σ a).toPerm)) := by
    apply Word.congr htgt
    intro a
    dsimp only [σ]
    rw [RightAction.toPerm_ofPerm]
    rfl
  apply Word.congr (Atom.Pointwise.kernelList V s (Y := fun a => Fin (n a)) σ e
    (fun a => List.finRange (n a)) (fun a => by simp [e]) hm hs hn ht)
  intro a
  exact congrArg (Codec.permutation _).list.put (congrArg
    (fun z : G a →* Perm (m a) => (Lifts.kernelList (u a) (v a) (f a) (s a)).map z)
    (numbered_act (u a) (hu a)))

end GI.RAM.ShortRead.Pullback
