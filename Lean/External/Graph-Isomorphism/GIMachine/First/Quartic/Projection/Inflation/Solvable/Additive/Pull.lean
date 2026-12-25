module

public import GIReduce.Algebra.Finite.Affine.Add
public import GIMachine.First.Quartic.Projection.Wide.Paired
public import GIReduce.Bound.Intersection.Encoding

@[expose] public section

/-!
# Exact additive preimages from two numbered domains

The inputs give the two generator lists with entries paired by index.
First test target membership. On success the paired sifting base yields
both the ordered kernel generators and the specified representative.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image Atom GI.Faithful GI.FiniteAlgebra.Transport

def reply {G : Type} [Group G] {n : ℕ} (u : G →* Perm n) (r : Option (GeneratorCoset G)) :=
  (Payload.cosetCodec n).option.put (r.map (GeneratorCoset.project u))

namespace Additive

open Atom.General.Paired GI.RAM.QuarticProjection.Wide

variable {α : Type} {Γ : Context α} (v w : α → View)
    (s : ∀ a, List (v a).G) (f : ∀ a, (v a).G → (w a).G)
    (hn : Num Γ (fun a => (v a).n)) (hm : Num Γ (fun a => (w a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (ht : PermList Γ (fun a => (s a).map fun g => (w a).act (f a g)))

include hn hm hs ht

theorem graph :
    PermList Γ (fun a => ((s a).map fun g => (g,f a g)).map (view (v a) (w a)).act) := by
  let q := fun a g => (view (v a) (w a)).act (g,f a g)
  have h := Pointwise.join_list (m := fun a => (w a).n) s (fun a => (v a).act) q
    (fun a g => (w a).act (f a g)) hn hm hs ht
    (fun a g => left (v a) (w a) (g,f a g)) (fun a g => right (v a) (w a) (g,f a g))
  apply Word.congr h
  intro a
  dsimp only
  rw [List.map_map]
  rfl

theorem pull (y : ∀ a, (w a).G) (hy : Scan.Table Γ (fun a => (w a).act (y a))) :
    Word Γ (fun a => reply (v a).act (pullElement (v a).D.ρ (w a).D.ρ
      (v a).D.points (w a).D.points ((s a).map fun g => (g,f a g)) (y a))) := by
  let ps := fun a => (s a).map fun g => (g,f a g)
  have hp := graph v w s f hn hm hs ht
  have hk := Joint.kernel v w ps hn hm hp
  have hr := Joint.recover v w ps hn hm hp y hy
  have he : PermList Γ (fun a => (GI.Paired.imageList (ps a)).map (w a).act) := by
    apply Word.congr ht
    intro a
    simp only [GI.Paired.imageList,ps,List.map_map,Function.comp_def]
  have yes := (Word.bit Γ true).append (Word.append hk hr)
  apply (Word.iteEq (he.member hy hm) (Num.const Γ 1) yes (Word.bit Γ false)).congr
  intro a
  dsimp only
  have ok : bit ((w a).act (y a) ∈ listGroup ((GI.Paired.imageList (ps a)).map (w a).act)) = 1 ↔
      Sift.fastMember (w a).D.ρ (w a).D.points (GI.Paired.imageList (ps a)) (y a) = true := by
    rw [Sift.fastMember_correct _ (w a).D.faithful _ (w a).D.covers,
      bit_eq, listGroup_map, Subgroup.mem_map_iff_mem (w a).faithful]
  rw [pullElement]
  by_cases h : bit ((w a).act (y a) ∈ listGroup ((GI.Paired.imageList (ps a)).map (w a).act)) = 1
  · rw [ite_eq_left h, ite_eq_left (ok.mp h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt ok.mpr h)]
    rfl

end Additive
end GI.RAM.First.Quartic.Inflation.Solvable
