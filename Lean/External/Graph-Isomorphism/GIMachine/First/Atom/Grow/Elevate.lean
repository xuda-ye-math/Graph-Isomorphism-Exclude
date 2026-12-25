module

public import GIMachine.First.Atom.View
public import GIMachine.First.Atom.Grow.Descent

@[expose] public section

/-!
# Lifting a normal piece to its parent domain

The abelian test is made on the child's generators before taking their
normal closure. The solvable branch uses the exact bounded descent.
Every other branch performs the same final compression as Domain.minimal.
-/

noncomputable section

namespace GI.RAM.First.Atom.Grow

open Formula GI.Service Image
open GI.Faithful (Perm)

section Map

variable (v : View) (s : List v.G) (hs : listGroup s = ⊤)

theorem elevate_map {S : Subgroup v.G} [S.Normal] {m : ℕ} (A : Piece S m) :
    (v.D.elevate s hs A).gens.map v.act =
      let a := A.gens.map (v.act.comp S.subtype)
      let l := Image.normal (s.map v.act) a
      if Service.trivial (NormalList.commutators a a) then
        descent (s.map v.act) l (v.n * v.n)
      else compressGenerators l := by
  dsimp only
  rw [abelian_map (v.act.comp S.subtype) (v.faithful.comp S.subtype_injective) A]
  unfold Domain.elevate
  split
  · rw [descend_map v.D v.act v.faithful v.size, grow_map v.D v.act v.faithful v.size,
      v.size, pow_two]
  · change (v.D.reduce (v.D.grow s A)).map v.act = _
    rw [v.reduce, grow_map v.D v.act v.faithful v.size]

end Map

section Formula

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)

theorem elevate (S : ∀ a, Subgroup (v a).G) [∀ a, (S a).Normal] {m : α → ℕ}
    (A : ∀ a, Piece (S a) (m a))
    (hn : Num Γ (fun a => (v a).n)) (hl : PermList Γ (fun a => (s a).map (v a).act))
    (ha : PermList Γ (fun a => (A a).gens.map ((v a).act.comp (S a).subtype))) :
    PermList Γ (fun a => ((v a).D.elevate (s a) (hs a) (A a)).gens.map (v a).act) := by
  have hJ := hl.normal ha hn
  have he := test (descent_word hl hJ hn (hn.mul hn)) (hJ.compressed hn)
    (isTrivial (ha.commutators ha hn) hn)
  apply Word.congr he
  intro a
  exact congrArg (Codec.permutation (v a).n).list.put
    (elevate_map (v a) (s a) (hs a) (A a)).symm

theorem minimal (g : ∀ a, (v a).G)
    (hm : ∀ a, MinimalNormal (Subgroup.normalClosure {g a}))
    (hn : Num Γ (fun a => (v a).n)) (hl : PermList Γ (fun a => (s a).map (v a).act))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    PermList Γ (fun a => ((v a).D.minimal _
      ((v a).D.normal_singleton (s a) (hs a) (g a)) (hm a)).gens.map (v a).act) := by
  have h1 := (PermList.empty (fun a => (v a).n)).cons hg
  apply Word.congr ((hl.normal h1 hn).compressed hn)
  intro a
  change _ = (Codec.permutation (v a).n).list.put
    (((v a).D.reduce ((v a).D.normal (s a) [g a])).map (v a).act)
  rw [(v a).reduce, Domain.normal, Image.normal_map _ (v a).D.faithful _ (v a).D.covers
    (v a).act (v a).faithful (v a).size, List.map_cons, List.map_nil]

end Formula

end GI.RAM.First.Atom.Grow
