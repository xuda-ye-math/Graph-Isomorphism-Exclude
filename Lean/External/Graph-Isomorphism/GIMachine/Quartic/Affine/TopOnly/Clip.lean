module

public import GIMachine.Quartic.Affine.TopOnly.Interface

@[expose] public section

/-!
# The quotient packet and the clipping operation

The quotient action and offset rows agree on the original generator
positions, even when several generators have the same top image.
The prefix operation on a raw answer also permits lists shorter than
the requested bound.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.TopOnly

open Formula Image GI.Faithful GI.Vector.Affine

theorem takeList {α : Type} {Γ : Context α} {n i : α → ℕ} {xs : ∀ a, List (Perm (n a))}
    (hn : Num Γ n) (hx : PermList Γ xs) (hi : Num Γ i) :
    PermList Γ (fun a => (xs a).take (i a)) := by
  have hl : Num Γ (fun a => ((xs a).take (i a)).length) :=
    (hi.iteLe hx.count hi hx.count).congr (fun _ => by rw [List.length_take, Nat.min_def])
  have data : Word Γ (fun a => ((xs a).take (i a)).flatMap (Codec.permutation _).put ++
      ((xs a).drop (i a)).flatMap (Codec.permutation _).put) :=
    hx.data.congr fun _ => by rw [← List.flatMap_append, List.take_append_drop]
  have last : Word Γ (fun a => ((xs a).drop (i a)).flatMap (Codec.permutation _).put) :=
    (data.afterFields ((hn.add (Num.const _ 1)).mul hl)).congr fun _ =>
      Restrict.after_perms _ _ 0
  exact PermList.build hl ((Restrict.before_word data last).congr fun _ =>
    Restrict.before_append _ _)

variable {α : Type} {Γ : Context α} {p d m n : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (f : ∀ a, (M a).G →* Perm (n a)) (hn : Num Γ n)
    (ht : PermList Γ (fun a => (M a).gens.map (f a)))

include h hn ht in
omit [∀ a, DecidableEq (P a)] in
theorem preserves (t : ∀ a, (x a).Through (f a)) :
    Data Γ (M := fun a => (t a).frame) (fun a => (f a).range.subtype)
      (fun a => (t a).job) := by
  refine ⟨h.prime,hn,h.width,?_,h.basis,?_,?_,h.target⟩
  · apply Word.congr ht
    intro a
    dsimp only [Job.Through.frame]
    rw [List.map_map]
    rfl
  · apply h.offsets.congr
    intro a
    apply congrArg (GI.RAM.Quartic.Elimination.rows (M a).coords.tests)
    change _ = ((M a).gens.map (f a).rangeRestrict).map (fun z => (x a).f ((t a).lift z))
    rw [List.map_map]
    exact List.map_congr_left fun g _ => ((t a).formula g).2.symm
  · apply h.actions.congr
    intro a
    unfold matrices
    apply congrArg Codec.nat.list.list.list.put
    dsimp only [Job.Through.frame, images, Job.Through.action]
    rw [List.map_map]
    apply List.map_congr_left
    intro g _
    dsimp only [Function.comp_apply]
    rw [((t a).formula g).1]
    rfl

end GI.RAM.First.Quartic.Inflation.Affine.TopOnly
