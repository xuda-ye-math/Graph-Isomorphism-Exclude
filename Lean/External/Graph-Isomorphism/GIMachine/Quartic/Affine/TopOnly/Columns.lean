module

public import GIMachine.First.Factor.Lift
public import GIMachine.First.Factor.Transport.Projection

@[expose] public section

/-!
# Paired columns for an unrestricted generator list

The projection may have a kernel and need not be onto. Both the lift
and the kernel calculation use the ordered chain of the supplied
generators. In particular the lift equality specifies the computed
representative, including its value outside the image.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.TopOnly.Columns

open Formula Image GI.Faithful

section One

variable {m n : ℕ} {G H : Type} [Group G] [Group H]
    (u : G →* Perm m) (v : H →* Perm n) (f : G →* H) (s : List G)

theorem kernel_eq :
    (Lifts.kernelList u v f s).map (u.prod (v.comp f)) =
      Factor.kernel (s.map (u.prod (v.comp f))) := by
  have h : Sift.Transport ((RightAction.ofPerm u).sum (RightAction.ofPerm (v.comp f)))
      (Factor.action m n) (u.prod (v.comp f)) (Equiv.refl _) := by
    rintro (i | i) g <;> rfl
  have ht := h.fastPointwise (Factor.initial m n) (Factor.rest m n) s
  simpa only [Equiv.coe_refl,List.map_id] using! ht

theorem pick_eq (y : H) :
    u (Lifts.preimage u v f s y) =
      (Factor.lift (s.map (u.prod (v.comp f))) (v y)).1 := by
  have h : Sift.Transport (Paired.action (RightAction.ofPerm u) (RightAction.ofPerm v))
      (Factor.action m n) (u.prodMap v) (Equiv.refl _) := by
    rintro (i | i) g <;> rfl
  have he : (Lifts.graphList f s).map (u.prodMap v) = s.map (u.prod (v.comp f)) := by
    rw [Lifts.graphList,List.map_map]
    rfl
  have hq : (u.prodMap v) (1,y) = (1,v y) := Prod.ext (map_one u) rfl
  have ht := h.recover (Factor.initial m n) (Factor.rest m n) (Lifts.graphList f s) (1,y)
  rw [he,hq] at ht
  simp only [Equiv.coe_refl,List.map_id] at ht
  exact congrArg Prod.fst ht

end One

variable {α : Type} {Γ : Context α} {m n : α → ℕ}
    {G H : α → Type} [∀ a, Group (G a)] [∀ a, Group (H a)]
    (u : ∀ a, G a →* Perm (m a)) (v : ∀ a, H a →* Perm (n a))
    (f : ∀ a, G a →* H a) (s : ∀ a, List (G a))
    (hm : Num Γ m) (hn : Num Γ n)
    (hs : PermList Γ (fun a => (s a).map (u a)))
    (ht : PermList Γ (fun a => (s a).map ((v a).comp (f a))))

include hm hn hs ht

theorem packed :
    Factor.Packed Γ (fun a => (s a).map ((u a).prod ((v a).comp (f a)))) := by
  let p := fun a => (u a).prod ((v a).comp (f a))
  have hw := Atom.Pointwise.join_list (m := n) s (fun a => u a)
    (fun a g => Factor.encodeColumn (m a) (n a) (p a g))
    (fun a g => v a (f a g)) hm hn hs ht (fun a g => Factor.left (p a g))
    (fun a g => Factor.right (p a g))
  apply Word.congr hw
  intro a
  dsimp only
  rw [List.map_map]
  rfl

theorem kernel :
    PermList Γ (fun a => (Lifts.kernelList (u a) (v a) (f a) (s a)).map (u a)) := by
  let l := fun a => Lifts.kernelList (u a) (v a) (f a) (s a)
  let p := fun a => (u a).prod ((v a).comp (f a))
  have hk := Factor.kernel_word hm hn (packed u v f s hm hn hs ht)
  have hw : PermList Γ (fun a => (l a).map (fun g =>
      Factor.encodeColumn (m a) (n a) (p a g))) := by
    apply Word.congr hk
    intro a
    dsimp only [l,p]
    rw [← kernel_eq,List.map_map]
    rfl
  exact Atom.Pointwise.left_list (m := n) l (fun a => u a)
    (fun a g => Factor.encodeColumn (m a) (n a) (p a g)) hm hn hw
    (fun a g => Factor.left (p a g))

theorem pick (y : ∀ a, H a) (hy : Scan.Table Γ (fun a => v a (y a))) :
    Scan.Table Γ (fun a => u a (Lifts.preimage (u a) (v a) (f a) (s a) (y a))) := by
  have hw := Factor.lift_word hm hn (packed u v f s hm hn hs ht) hy
  apply Word.congr (Factor.unpack hm hn hw).left
  intro a
  dsimp only
  rw [pick_eq]

end GI.RAM.First.Quartic.Inflation.Affine.TopOnly.Columns
