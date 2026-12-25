module

public import Isomorphism.Quartic.Affine.Height.Rates.Result
public import GIMachine.First.Affine.Chart.Locate.Order
public import GIReduce.Bound.Height.Rows.Size

@[expose] public section

/-!
# The local alphabet size

The recognition routine returns zero on the regular branch and the
natural alternating degree on the other branch. On the regular branch,
the existing unary cap bounds the whole simple group, so its order can
be counted by the bounded listing procedure.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Rows GI.Height GI.Height.Compute
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.Tables.Fixed.Recognition (order_eq)

theorem alphabet_size (v : Atom.View) [IsSimpleGroup v.G] [Group.IsPerfect v.G]
    (s : List v.G) (hs : listGroup s = ⊤) (A : Alphabet v.G) :
    let k := (Detect.recognize v.D s hs).getD 0
    (if k = 0 then v.D.order s else k) = A.points.length := by
  dsimp only
  cases h : Detect.recognize v.D s hs with
  | none =>
    rw [A.small_card ((Detect.recognize_none v.D s hs).mp h),order_eq v.D s hs]
    rfl
  | some k =>
    obtain ⟨hk,⟨e⟩⟩ := (Detect.recognize_iff v.D s hs).mp h
    have h5 : 5 ≤ k := by omega
    have hl : 9 ≤ GI.Height.letters v.G := (letters_eq h5 e).symm ▸ hk
    rw [A.large_card hl,letters_eq h5 e]
    exact ite_eq_right (by change k ≠ 0; omega)

variable {α : Type} {Γ : Formula.Context α}

theorem size_num (v : α → Atom.View) [∀ i, IsSimpleGroup (v i).G]
    [∀ i, Group.IsPerfect (v i).G]
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (A : ∀ i, Alphabet (v i).G) (hn : Num Γ (fun i => (v i).n)) (hl : Shown Γ v s)
    {c : α → ℕ} (hc : Num Γ c) (h : ∀ i, Nat.card (v i).G ≤ c i) :
    Num Γ (fun i => (A i).points.length) := by
  have hw := Affine.Chart.Locate.order_num v s c hn hl hc (fun i => by
    rw [order_eq (v i).D (s i) (hs i)]
    exact h i)
  have hd := recognized binary_order (trials binary_order) profiles v s hs hn hl
  exact (hd.iteEq (Num.const Γ 0) hw hd).congr
    (fun i => alphabet_size (v i) (s i) (hs i) (A i))

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
