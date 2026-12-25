module

public import Isomorphism.First.Alternative.Short.Pullback.Coset
public import GIMachine.First.Listed.Merge.Word
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Merging cosets in the action of a row stabilizer

The generating list certifies a numbered presentation of the row
group. The stream includes a tag for every failed comparison and
retains exactly the order in which representatives were traversed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.FiniteAlgebra.Dispatch

private theorem mergeStream {n : ℕ} {G : Type} [Group G] (u : G →* Perm n)
    (inj : Function.Injective u) (s : List G) (hs : listGroup s = ⊤)
    (zs : List (Option (GeneratorCoset G))) :
    Listed.Merge.raw n (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply u)) =
      Solvable.reply u (GeneratorCoset.merge zs) := by
  let R : Numbered n n G :=
    { action := u
      injective := inj
      gens := s
      generated := hs
      classBound := GammaHat.of_injective u inj (GammaHat.perm (by simp)) }
  have h := Listed.Merge.raw_eq R zs
  rw [Listed.Merge.stream_eq] at h
  exact h

variable {α : Type} {Γ : Context α} {n : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

theorem mergeShifted (u : ∀ i, G i →* Perm (n i)) (inj : ∀ i, Function.Injective (u i))
    (s : ∀ i, List (G i)) (hs : ∀ i, listGroup (s i) = ⊤)
    (K : ∀ i, Subgroup (G i)) (l : ∀ i, List (G i))
    (z : ∀ i, G i → Option (GeneratorCoset (K i)))
    (hn : Num Γ n) (hl : PermList Γ (fun i => (l i).map (u i)))
    (run : ∀ {β : Type} {Δ : Context β} (e : β → α) (a : Γ.Key → Δ.Key),
      (∀ k j, Δ.val (a k) j = Γ.val k (e j)) →
      ∀ g : ∀ j, G (e j), Scan.Table Δ (fun j => u (e j) (g j)) →
      Word Δ (fun j => GI.RAM.ShortRead.Pullback.reply ((u (e j)).comp (K (e j)).subtype)
        (z (e j) (g j)))) :
    Word Γ (fun i => Solvable.reply (u i)
      (GeneratorCoset.merge ((l i).map fun g => Result.shift (K i).subtype g (z i g)))) := by
  let b := fun i => (l i).length
  let reply := fun i g => Result.shift (K i).subtype g (z i g)
  have count := Atom.Probe.count (l := l) (f := fun i => u i) hl
  have entries := Atom.Probe.entries (l := l) (f := fun i => u i) hl hn
  have hz := run (Δ := Γ.bindFin b) Sigma.fst some (fun _ _ => rfl)
    (fun t => (l t.1).get t.2) entries
  have shifted := Solvable.shift (Γ := Γ.bindFin b) (G := fun t => G t.1)
    (H := fun t => K t.1) (n := fun t => n t.1)
    (fun t => u t.1) (fun t => (K t.1).subtype) (fun t => (l t.1).get t.2)
    (fun t => z t.1 ((l t.1).get t.2)) (hn.liftFin b) entries hz
  have all := Restrict.flatMap_word (l := l)
    (f := fun i g => Solvable.reply (u i) (reply i g)) count shifted
  have stream : Word Γ (fun i => Codec.nat.put ((l i).map (reply i)).length ++
      ((l i).map (reply i)).flatMap (Solvable.reply (u i))) := by
    apply (count.put.append all).congr
    intro i
    rw [List.length_map,List.flatMap_map]
  exact (Listed.Merge.raw_word hn stream).congr fun i => mergeStream (u i) (inj i) (s i) (hs i) _

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
