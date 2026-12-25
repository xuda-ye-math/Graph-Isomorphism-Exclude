module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Capacity

@[expose] public section

/-!
# Reading a suspended comparison

The ordered numbering is induced by the original letter list. The
current subgroup and tail are stored separately from the original
matrices, so a supplied cut only replaces the last coset.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} {E : Encoding D}
    {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Node B read}

structure Visible (E : Encoding D) (Γ : Context α) (x : α → Node B read) : Prop where
  degree : Num Γ (fun i => (read (x i).p).degree)
  budget : Num Γ (fun i => 2 ^ (read (x i).p).degree)
  data : Word Γ (fun i => E.data (x i).p)
  forest : Word Γ (fun i => E.forest (x i).p (x i).frame.forest)
  coset : Word Γ (fun i => translate (x i))

namespace Visible

theorem of_frame {n : α → ℕ} (hn : Num Γ n) (h : ∀ i, 2 ^ (read (x i).p).degree ≤ n i)
    (w : Word Γ (fun i => E.frame (x i))) : Visible E Γ x := by
  have hs : Num Γ (fun i => (read (x i).p).degree) := by
    apply w.headField.congr
    intro i
    simp only [Encoding.frame,Encoding.header,List.append_assoc,field_zero]
  have hb := (Cap.capped hn hs).congr fun i => min_eq_right (h i)
  refine ⟨hs,hb,?_,?_,?_⟩
  · apply (Replay.leading (Replay.payload w)).congr
    intro i
    simp only [Encoding.frame,Encoding.header,List.append_assoc,Replay.body_tag,Replay.part_wrap]
  · apply (Replay.leading (Replay.suffix (Replay.payload w))).congr
    intro i
    simp only [Encoding.frame,Encoding.header,List.append_assoc,Replay.body_tag,
      Replay.rest_wrap,Replay.part_wrap]
  · apply (Replay.suffix (Replay.suffix (Replay.payload w))).congr
    intro i
    simp only [Encoding.frame,Encoding.header,List.append_assoc,Replay.body_tag,Replay.rest_wrap]

variable (h : Visible E Γ x)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ a i, Δ.val (k a) i = Γ.val a (e i)) : Visible E Δ (x ∘ e) :=
  ⟨h.degree.pull e k he,h.budget.pull e k he,h.data.pull e k he,
    h.forest.pull e k he,h.coset.pull e k he⟩

theorem reindex (e : β → α) : Visible E (Γ.reindex e) (x ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem header : Word Γ (fun i => E.header (x i)) :=
  h.degree.put.append ((Replay.wrapping h.data).append (Replay.wrapping h.forest))

theorem frame : Word Γ (fun i => E.frame (x i)) :=
  h.header.append h.coset

theorem generators :
    PermList Γ (fun i => (x i).frame.l.map (action (read (x i).p))) :=
  (Solvable.parts (fun i => action (read (x i).p))
    (fun i => some ⟨(x i).frame.l,(x i).frame.z⟩) h.degree h.coset).1

theorem tail : Scan.Table Γ (fun i => action (read (x i).p) (x i).frame.z) :=
  (Solvable.parts (fun i => action (read (x i).p))
    (fun i => some ⟨(x i).frame.l,(x i).frame.z⟩) h.degree h.coset).2

theorem compare : Word Γ (fun i => E.input (.compare (x i))) := Replay.tag 0 h.frame

theorem restrict (a : ∀ i, D.Normal (x i)) (w : Word Γ (fun i => E.normal (x i) (a i))) :
    Word Γ (fun i => E.input (.restrict (x i) (a i))) :=
  Replay.tag 1 ((Replay.wrapping w).append h.frame)

end Visible

theorem initial (p : α → P) (l : ∀ i, List (read (p i)).G) (top : ∀ i, listGroup (l i) = ⊤)
    (hs : Num Γ (fun i => (read (p i)).degree))
    (hb : Num Γ (fun i => 2 ^ (read (p i)).degree))
    (hd : Word Γ (fun i => E.data (p i)))
    (ht : Word Γ (fun i => E.forest (p i) (B.start (read (p i)))))
    (hl : PermList Γ (fun i => (l i).map (action (read (p i))))) :
    Visible E Γ (fun i => Contract.root (p i) (l i) (top i)) := by
  refine ⟨hs,hb,hd,ht,?_⟩
  have first : Word Γ (fun i => Solvable.reply (action (read (p i))) (some ⟨l i,1⟩)) := by
    apply ((Word.bit Γ true).append (Word.append hl (Scan.Table.identity hs))).congr
    intro i
    change _ = true :: ((Codec.permutation _).list.put ((l i).map (action (read (p i)))) ++
      (Codec.permutation _).put (action (read (p i)) 1))
    rw [map_one]
    rfl
  exact ScanRAM.shorten (fun i => action (read (p i))) (fun i => faithful (read (p i)))
    hs (fun i => (read (p i)).D.test) (fun i => (read (p i)).D.correct)
    (fun i => some ⟨l i,1⟩) first

end GI.RAM.Auxiliary.SingleExponential.Adaptive
