module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Half

@[expose] public section

/-!
# Inserting the transported halves

The complementary patch is obtained by subtraction. The two lists of
patches update the original tree in canonical order. Testing the new
subgroup requires just one image of the selected reference mask.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open TreeWire

section

variable {q : Instance} {x : Frame Forest.history q} (R : Forest.Crown x) (u : Forest.Top x)

def patches :=
  let l := Forest.Order.entries q (R.members u)
  (l.map fun b => R.side u b (Forest.Half.set u)) ++
    (l.map fun b => R.side u b (Forest.Half.set u)ᶜ)

theorem patches_all : (patches R u).toFinset = (Forest.Half.change u R).extra := by
  ext a
  rw [Forest.Tree.Bisect.mem_extra,List.mem_toFinset]
  simp only [patches,List.mem_append,List.mem_map,Forest.Order.full,true_and]
  constructor
  · rintro (⟨b,h⟩|⟨b,h⟩)
    · exact ⟨b,true,h⟩
    exact ⟨b,false,h⟩
  rintro ⟨b,_|_,h⟩
  · exact .inr ⟨b,h⟩
  exact .inl ⟨b,h⟩

end

private theorem append {α : Type} {Γ : Context α} {X : α → Type} {f : ∀ i, X i → Bits}
    {l r : ∀ i, List (X i)} (hl : Archive.Visible Γ f l) (hr : Archive.Visible Γ f r) :
    Archive.Visible Γ f (fun i => l i ++ r i) :=
  Archive.Records.congr (Archive.Records.append hl hr) (fun _ => List.map_append.symm)

namespace Input

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)} (v : Input Γ x)
    (R : ∀ i, Forest.Crown (x i)) (u : ∀ i, Forest.Top (x i))
    (hu : Cover.Shown Γ (fun i => board (q i)) (fun i => (u i).val))

include v hu

theorem halves : Cover.Roster Γ (fun i => board (q i)) (fun i => patches (R i) (u i)) := by
  let l := fun i => Forest.Order.entries (q i) ((R i).members (u i))
  let n := fun i => (l i).length
  let a := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  have h := Family.typed (v.members R u hu)
  have ha := Archive.Visible.entries h
  have t := (v.liftFin n).side (fun z => R z.1) (fun z => u z.1)
    (hu.liftFin n) a ha
  have s : Cover.Shown (Γ.bindFin n) (fun z => board (q z.1))
      (fun z => (R z.1).side (u z.1) (a z) (Forest.Half.set (u z.1))ᶜ) := by
    apply (Cover.Shown.diff (Γ := Γ.bindFin n) (A := fun z => board (q z.1))
      (I := fun z => (a z).val)
      (J := fun z => (R z.1).side (u z.1) (a z) (Forest.Half.set (u z.1))) ha t).congr
    intro z
    exact congrArg (board (q z.1)).code (Forest.Half.other _ _ _)
  have left := Archive.map (f := fun i => (board (q i)).code) l (fun i b =>
    (R i).side (u i) b (Forest.Half.set (u i)))
    (Archive.Visible.count h) t
  have right := Archive.map (f := fun i => (board (q i)).code) l (fun i b =>
    (R i).side (u i) b (Forest.Half.set (u i))ᶜ)
    (Archive.Visible.count h) s
  exact append left right

theorem bisect (h : ∀ i, ¬Forest.Small (R i) (u i)) :
    Physical Γ x (fun i => Forest.Half.cut (u i) (R i) (h i)) := by
  constructor
  · apply extend q _ _ v.degree v.budget v.forest _ (v.halves R u hu)
    intro i
    rw [patches_all]
    rfl
  intro β Δ e k he g hg
  let s := fun i => Forest.Tree.join (Forest.Half.set (u (e i)))
  have hs : Cover.Shown Δ (fun i => board (q (e i))) s := (v.halfMask u hu).pull e k he
  have t := transport (q ∘ e) s hs (fun i => (g i).val) hg
  exact (Cover.Shown.equal t hs).congr fun _ =>
    congrArg bit (propext (Forest.Half.mem_cut _ _ _ _).symm)

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
