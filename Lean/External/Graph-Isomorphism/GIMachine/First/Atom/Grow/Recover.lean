module

public import GIMachine.First.Atom.Grow.Elevate
public import GIMachine.First.Atom.Grow.Outside

@[expose] public section

/-!
# Recovering a dense normal piece from the point stabilizer

Keep the optional witness as a counted list. The first scan and the
centralizer search both return at most one candidate. The empty answer
of either search keeps the original normal closure.
-/

noncomputable section

namespace GI.RAM.First.Atom.Grow

open Formula GI.Service Image
open GI.Faithful (Perm)

section Map

variable (v : View) (s : List v.G) (x : v.X) {m : ℕ}
    (A : Piece (v.D.ρ.stabilizer x) m)

def witness : List (Perm v.n) :=
  let E := v.D.restrict (v.D.ρ.stabilizer x)
  let l := v.D.stab (v.D.grow s A) x
  (E.outside l A.gens).toList.flatMap fun g =>
    ((E.centralize A.gens g).toList.map Prod.snd).map
      (v.act.comp (v.D.ρ.stabilizer x).subtype)

theorem witness_length : (witness v s x A).length ≤ 1 := by
  unfold witness
  dsimp only
  cases (v.D.restrict (v.D.ρ.stabilizer x)).outside (v.D.stab (v.D.grow s A) x) A.gens with
  | none => exact Nat.zero_le _
  | some g =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_map]
    cases (v.D.restrict (v.D.ρ.stabilizer x)).centralize A.gens g <;> simp

theorem stab_map (l : List v.G) :
    (v.D.stab l x).map (v.act.comp (v.D.ρ.stabilizer x).subtype) =
      (v.D.fix x l).map v.act := by
  change (v.D.stab l x).map (v.act ∘ (v.D.ρ.stabilizer x).subtype) = _
  rw [← List.map_map, Domain.stab, liftList_map]

theorem recover_map :
    (v.D.recover s x A).map v.act =
      let a := A.gens.map (v.act.comp (v.D.ρ.stabilizer x).subtype)
      let l := Image.normal (s.map v.act) a
      if Service.trivial (NormalList.commutators a a) then bracket (s.map v.act) l
      else if (witness v s x A).length = 0 then l
      else Image.normal (s.map v.act) (witness v s x A) := by
  dsimp only
  rw [abelian_map (v.act.comp (v.D.ρ.stabilizer x).subtype)
    (v.faithful.comp (v.D.ρ.stabilizer x).subtype_injective) A]
  unfold Domain.recover
  dsimp only
  split
  · rw [bracket_map v.D v.act v.faithful v.size, grow_map v.D v.act v.faithful v.size]
  · unfold witness
    dsimp only
    split
    · next h =>
      simp only [h]
      exact grow_map v.D v.act v.faithful v.size s A
    · next g h =>
      simp only [h]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      split
      · next e =>
        simp only [e]
        exact grow_map v.D v.act v.faithful v.size s A
      · next l y e =>
        simp only [e]
        exact Image.normal_map v.D.ρ v.D.faithful v.D.points v.D.covers
          v.act v.faithful v.size s [y.val]

end Map

section Formula

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X) {m : α → ℕ}
    (A : ∀ a, Piece ((v a).D.ρ.stabilizer (x a)) (m a))

theorem grow (hn : Num Γ (fun a => (v a).n))
    (hl : PermList Γ (fun a => (s a).map (v a).act))
    (ha : PermList Γ (fun a => (A a).gens.map
      ((v a).act.comp ((v a).D.ρ.stabilizer (x a)).subtype))) :
    PermList Γ (fun a => ((v a).D.grow (s a) (A a)).map (v a).act) := by
  apply Word.congr (hl.normal ha hn)
  intro a
  exact congrArg (Codec.permutation (v a).n).list.put
    (grow_map (v a).D (v a).act (v a).faithful (v a).size (s a) (A a)).symm

theorem recover (hn : Num Γ (fun a => (v a).n))
    (hl : PermList Γ (fun a => (s a).map (v a).act))
    (ha : PermList Γ (fun a => (A a).gens.map
      ((v a).act.comp ((v a).D.ρ.stabilizer (x a)).subtype)))
    (hw : PermList Γ (fun a => witness (v a) (s a) (x a) (A a))) :
    PermList Γ (fun a => ((v a).D.recover (s a) (x a) (A a)).map (v a).act) := by
  have hJ := hl.normal ha hn
  have h0 : PermList Γ (fun a => if (witness (v a) (s a) (x a) (A a)).length = 0 then
      Image.normal ((s a).map (v a).act) ((A a).gens.map
        ((v a).act.comp ((v a).D.ρ.stabilizer (x a)).subtype))
      else Image.normal ((s a).map (v a).act) (witness (v a) (s a) (x a) (A a))) := by
    apply (Word.iteEq hw.count (Num.const _ 0) hJ (hl.normal hw hn)).congr
    intro a
    dsimp only
    split <;> rfl
  have he := test (bracket_word hl hJ hn) h0 (isTrivial (ha.commutators ha hn) hn)
  apply Word.congr he
  intro a
  exact congrArg (Codec.permutation (v a).n).list.put
    (recover_map (v a) (s a) (x a) (A a)).symm

end Formula

end GI.RAM.First.Atom.Grow
