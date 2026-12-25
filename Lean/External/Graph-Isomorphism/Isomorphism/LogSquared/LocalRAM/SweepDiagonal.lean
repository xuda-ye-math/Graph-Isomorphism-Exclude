module

public import Isomorphism.LogSquared.LocalRAM.SweepFinish

@[expose] public section

/-! # The diagonal test with the inverse offset on the second column -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

variable {m s k n a : ℕ} {G Q : Type} [Group G] [Group Q] [DecidableEq G]

def paired (x : Port) (H : Room x a Q) (t : Paired x.d m s k n G Q)
    (hw : t.width^3 ≤ H.W) (hc : GammaHat x.d G) (hr : ∀ j, Nat.card (t.B.fiber j) ≤ a)
    (ht : t.test = true) (u v : Perm n) : Job where
  x := x
  m := m
  s := s
  k := k
  n := n*n
  l := _
  a := a
  G := G
  Q := Q
  t := t.diagonal u v
  A := t.parts
  W := H.W
  fee := H.fee
  space := H.space
  packets := H.packets
  width := hw
  parts := t.parts_width
  pad := t.focusPad.trans hw
  C := t.movingRows u v hc hr
  link := t.B.linkage _ (t.test_iff.mp ht)

section
variable {α : Type} {Γ : Context α} {x : α → Port}
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)] [∀ i, DecidableEq (G i)]
    {m s k n a : α → ℕ} (H : ∀ i, Room (x i) (a i) (Q i))
    (t : ∀ i, Paired (x i).d (m i) (s i) (k i) (n i) (G i) (Q i))
    (hw : ∀ i, (t i).width^3 ≤ (H i).W) (hc : ∀ i, GammaHat (x i).d (G i))
    (hr : ∀ i j, Nat.card ((t i).B.fiber j) ≤ a i) (ht : ∀ i, (t i).test = true)
    (u v : ∀ i, Perm (n i))

abbrev test (i : α) := Focused.Diagonal.run (x i).tables (H i).space (H i).packets
  (t i) (hw i) (hc i) (hr i) (ht i) (u i) (v i) (H i).fee

theorem diagonal (data : PairData Γ t) (hu : Scan.Table Γ u) (hv : Scan.Table Γ v)
    (tables : TablesPlay Γ x) (good : ∀ i q, Wide.valid q ((x i).f q)) :
    Plays Γ (fun i => (x i).log (test H t hw hc hr ht u v i))
      (fun i => Solvable.reply (t i).cover
        ((x i).output (test H t hw hc hr ht u v i))) := by
  let w := fun i => paired (x i) (H i) (t i) (hw i) (hc i) (hr i) (ht i) (u i) (v i)
  have h : Known Γ w := ⟨data.diagonal hu hv,data.regions,data.partAction,
    data.control hu hv hc hr,tables,good⟩
  exact h.solve

end

end GI.LogSquared.Wide.Wire.Sweep
end
