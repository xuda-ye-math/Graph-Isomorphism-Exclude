module

public import GIMachine.First.Atom.Strip.Sequence
public import GIMachine.First.Atom.Probe.Fix

@[expose] public section

/-!
# Formula for stripping an ordered prefix of a tentative chain

This follows the selected transversal representatives literally,
including the identity fallback for an unsuccessful orbit lookup.
-/

namespace GI.RAM.First.Atom.Strip

open Formula

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (xs : ∀ a, List (v a).X) (g : ∀ a, (v a).G)

theorem next (i : ∀ a, Fin (xs a).length)
    (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hi : Num Γ (fun a => (i a).val))
    (hg : Scan.Table Γ (fun a => (v a).act (part (v a) (s a) (xs a) (g a) (i a).val))) :
    Scan.Table Γ (fun a => (v a).act (part (v a) (s a) (xs a) (g a) ((i a).val+1))) := by
  have h := orbitAt v s xs i hn hs hx hi
  have y := Pointwise.get_num v xs i hx hi
  apply Word.congr (Probe.residual v
    (fun a => Sift.orbitReps (v a).D.ρ ((xs a).get (i a))
      (Sift.fixMany (v a).D.ρ ((xs a).take (i a).val) (s a)))
    (fun a => (xs a).get (i a)) (fun a => part (v a) (s a) (xs a) (g a) (i a).val) hn h y hg)
  intro a
  exact congrArg (fun r => (Codec.permutation (v a).n).put ((v a).act r))
    (part_next (v a) (s a) (xs a) (g a) (i a)).symm

private theorem retain {β : Type} {D : Context β} {n : β → ℕ}
    {l : ∀ a, List (Faithful.Perm (n a))} (h : Image.PermList D l) (w : β → Bits) :
    Image.PermList (D.adjoin w) l :=
  Word.pull h id some (fun _ _ => rfl)

private theorem retainWord {β : Type} {D : Context β} {w : β → Bits} (h : Word D w)
    (t : β → Bits) : Word (D.adjoin t) w :=
  h.pull id some (fun _ _ => rfl)

private theorem next_fin (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun i => ((v a).e i).val))) :
    let N := fun a => (xs a).length
    let u := fun a => part (v a) (s a) (xs a) (g a)
    Scan.Table ((Γ.bindFin N).adjoin (fun z =>
      (Codec.permutation (v z.1).n).put ((v z.1).act (u z.1 z.2.val))))
      (fun z => (v z.1).act (u z.1 (z.2.val+1))) := by
  intro N u
  let Δ := (Γ.bindFin N).adjoin (fun z =>
    (Codec.permutation (v z.1).n).put ((v z.1).act (u z.1 z.2.val)))
  have size := retainWord (hn.liftFin N).ones (Δ.val none)
  have list := retain (hs.liftFin N) (Δ.val none)
  have points := retainWord (hx.liftFin N) (Δ.val none)
  have index := retainWord (Num.finIndex Γ N).ones (Δ.val none)
  exact next (fun z : Σ a, Fin (N a) => v z.1) (fun z => s z.1) (fun z => xs z.1)
    (fun z => g z.1) Sigma.snd (Γ := Δ) size list points index (Word.input Δ none)

theorem strip (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun i => ((v a).e i).val)))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Scan.Table Γ (fun a => (v a).act (Sift.strip (v a).D.ρ (xs a) (s a) (g a))) := by
  let N := fun a => (xs a).length
  let u := fun a => part (v a) (s a) (xs a) (g a)
  have step := next_fin v s xs g hn hs hx
  have h0 : Scan.Table Γ (fun a => (v a).act (u a 0)) := by
    apply Word.congr hg
    intro a
    simp only [u,part,List.take_zero,Sift.strip]
  apply Word.congr (iterate v N u hn (Pointwise.count_num v xs hx) h0 step)
  intro a
  simp only [N,u,part,List.take_length]

end GI.RAM.First.Atom.Strip
