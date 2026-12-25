module

public import Isomorphism.First.Quartic.Ordinary.Slices.Frame
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Columns

@[expose] public section

/-!
# Recovering the ordinary stopping slice at any exit

A nonempty slot set provides one installed row. Removing the
relation suffix from its second coordinates recovers the kernel
generators. With no slots the owner map forces an empty point
domain, so the compressed slice has no generators. The original
list need not be empty in this case.
-/

namespace GI.Quartic.Large.Linear.Engine.Slices

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful GI.RAM.FrameTable
open GI.Quartic.OrdinaryRAM.Regular.Layers.Pair (firstBatch prefixSecond)

variable {α : Type} {Γ : Context α} {x : α → Sample}

theorem ordinary_roots (hx : Given Γ x phase) {F : ∀ i, Ordinary.Frame (x i).j}
    (he : ∀ i, 0 < (F i).m) (hF : Word Γ (fun i => shortWord (F i))) :
    First.Image.PermList Γ (fun i => roots (F i)) := by
  have row := firstBatch hx.n he (fun i => lookupList (F i)) (fields hF).2
  have hr : Num Γ (fun i => (x i).j.cover.relations.length) :=
    hx.relations.count.congr fun _ => List.length_map _
  apply Word.congr (prefixSecond hx.n row (row.count.sub hr) (fun _ => Nat.sub_le ..))
  intro i
  exact congrArg (Codec.permutation _).list.put (column_eq (F i) ⟨0,he i⟩)

theorem ordinary_goal (hx : Given Γ x phase) {F : ∀ i, Ordinary.Frame (x i).j}
    (he : ∀ i, 0 < (F i).m) (hF : Word Γ (fun i => shortWord (F i))) :
    At Γ x (fun i => (F i).goal (x i).hd) :=
  @ofList phase α Γ x hx (fun i => (F i).kernel) (fun i => (F i).normal)
    (fun i => (F i).generators) (fun i => (F i).generated) (ordinary_roots hx he hF)

theorem zero_gens {d : ℕ} {j : Internal d} (F : Ordinary.Frame j)
    (hd : 5 ≤ d) (h : F.m = 0) : (F.goal hd).gens = [] := by
  have empty : j.degree = 0 := by
    by_contra hn
    have i := F.owner ⟨0,Nat.pos_of_ne_zero hn⟩
    have hlt := i.isLt
    omega
  have bound : (F.goal hd).gens.length ≤ j.degree^2 := (F.goal hd).length
  rw [empty] at bound
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)

theorem zero_kernel {d : ℕ} {j : Internal d} (F : Ordinary.Frame j)
    (hd : 5 ≤ d) (h : F.m = 0) : F.kernel = ⊥ := by
  change (F.goal hd).group = ⊥
  rw [← (F.goal hd).generated,zero_gens F hd h]
  simp [listGroup]

theorem ordinary_goal_all (hx : Given Γ x phase) {F : ∀ i, Ordinary.Frame (x i).j}
    (hF : Word Γ (fun i => shortWord (F i))) :
    At Γ x (fun i => (F i).goal (x i).hd) := by
  refine First.Image.cases_word (First.Image.bit_isZero (count hF)) ?_ ?_
  · let e := @Subtype.val α (fun i => (F i).m = 0)
    apply Word.congr (First.Image.PermList.empty (fun a => (x (e a)).j.degree))
    intro a
    exact congrArg (fun l : List (x a.val).j.cover.group =>
      (Codec.permutation (x a.val).j.degree).list.put (l.map (x a.val).j.cover.group.subtype))
      (zero_gens (F a.val) (x a.val).hd a.property).symm
  · let e := @Subtype.val α (fun i => ¬ (F i).m = 0)
    exact ordinary_goal (hx.reindex e) (F := fun a => F (e a))
      (fun a => Nat.pos_of_ne_zero a.property) (hF.reindex e)

end GI.Quartic.Large.Linear.Engine.Slices

