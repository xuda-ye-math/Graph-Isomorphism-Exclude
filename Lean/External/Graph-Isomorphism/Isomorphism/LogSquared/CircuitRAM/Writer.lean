module

public import Isomorphism.LogSquared.CircuitRAM.Blocks

@[expose] public section

/-! # Polynomial bit formulas for the complete construction trace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Atom
open GI.Faithful (Perm)
namespace Wire

variable {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G)
    (xs : ∀ a, List (v a).X)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))

include hn hs hx

theorem passes :
    PermList Γ (fun a => (rows (v a).D.ρ (xs a) (s a)).map (v a).act) ∧
    PermList Γ (fun a => (trials (v a).D.ρ (xs a) (s a)).map (v a).act) := by
  let m := fun a => (xs a).length
  have n := Pointwise.count_num v xs hx
  have l := level (fun z : Σ a, Fin (m a) => v z.1) (fun z => s z.1) (fun z => xs z.1)
    (hn.liftFin m) (hs.liftFin m) (hx.liftFin m) Sigma.snd (Num.finIndex Γ m)
  exact ⟨rowsAt v _ xs (fun a => block (v a) (xs a) (s a)) n l.1 (fun a => blocks_eq _ _ _),
    rowsAt v _ xs (fun a => tests (v a) (xs a) (s a)) n l.2 (fun a => tests_eq _ _ _)⟩

theorem round_word :
    PermList Γ (fun a => (epoch (v a).D.ρ (xs a) (s a)).map (v a).act) := by
  obtain ⟨x,y⟩ := passes v s xs hn hs hx
  apply Word.congr (x.append y)
  intro a
  simp only [epoch,List.map_append]

theorem all_rounds (k : α → ℕ) (hk : Num Γ k) :
    PermList Γ (fun a => (history (v a).D.ρ (xs a) (s a) (k a)).map (v a).act) := by
  let u := fun z : Σ a, Fin (k a) => v z.1
  let ps := fun z : Σ a, Fin (k a) => xs z.1
  let ls := fun z : Σ a, Fin (k a) => rebuild (u z).D.ρ (ps z) z.2.val (s z.1)
  have b := Strong.rebuild u (fun z => s z.1) ps (fun z => z.2.val)
    (hn.liftFin k) (hs.liftFin k) (hx.liftFin k) (Num.finIndex Γ k)
  exact times v (fun a j => epoch (v a).D.ρ (xs a)
    (rebuild (v a).D.ρ (xs a) j (s a))) hk
    (round_word u ls ps (hn.liftFin k) b (hx.liftFin k))

theorem write (g : ∀ a, (v a).G) (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    PermList Γ (fun a => (tape (v a).D.ρ (xs a) (s a) (g a)).map (v a).act) := by
  let k := fun a => (xs a).length * Fintype.card (v a).X + 1
  have hk : Num Γ k := ((Pointwise.count_num v xs hx).mul
    (hn.congr (fun a => (v a).size.symm))).add (Num.const _ 1)
  let l := fun a => strongList (v a).D.ρ (xs a) (s a)
  have b := Strong.strongList v s xs hn hs hx
  have first := all_rounds v s xs hn hs hx k hk
  have middle := (passes v l xs hn b hx).1
  have last := reversed v l xs hn b hx g hg
  apply Word.congr ((first.append middle).append last)
  intro a
  simp only [tape,preparation,List.map_append,k,l]

end Wire

end GI.LogSquared.StraightLine
end
