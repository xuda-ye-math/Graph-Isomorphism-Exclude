module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Rows
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Physical motion on the common padded grid

The slot column determines the destination row. The element of the
cover acts by conjugation on the accepted subgroup. Its action on
the mark is computed inside the two prepared boards, including the
case of an inactive letter at the end of the row.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central


namespace Layer

variable (x : Layer) (g : x.X.H)

abbrev markMap := x.motion.marks.comp x.q

abbrev pass (i : x.X.I) : Board.Pass (x.board i) (x.board (x.perm g i)) :=
  (x.valid.rowAction x.accepted x.common).pass g i _ rfl

theorem conjugate (hs : x.X.MaskSpec) (i : x.X.I) :
    Heavy.ByConj (x.X.onKernel hs) (x.pass g i) (x.X.cover g) := by
  intro w
  change x.X.cover (g * w.val.val * g⁻¹) = x.X.cover g * x.X.cover w.val.val * (x.X.cover g)⁻¹
  rw [map_mul,map_mul,map_inv]

abbrev owner (k : Fin (x.size * x.width)) := x.num.symm k.divNat

theorem owner_code (k : Fin (x.size * x.width)) : x.X.code (x.owner k) = k.val / x.width + 1 := by
  rw [x.code,owner,x.num.apply_symm_apply]
  rfl

theorem target_code (i : x.X.I) :
    x.X.code (x.perm g i) = (x.rowMap g (x.num i)).val + 1 := by
  rw [x.code,x.row_apply]

theorem mark_value (k : Fin (x.size * x.width)) :
    (x.markMap g k).val =
      ((x.pass g (x.owner k)).stretch (x.valid.mark_le x.accepted _) k.modNat).val +
        x.width * (x.rowMap g k.divNat).val := by
  have he : Wreath.blockLetters x.num x.width (x.owner k,k.modNat) = k := by
    change finProdFinEquiv (x.num (x.num.symm k.divNat),k.modNat) = _
    rw [x.num.apply_symm_apply]
    exact finProdFinEquiv.apply_symm_apply k
  have hm := x.valid.motion_marks x.accepted x.common x.linked x.onto g (x.owner k) _
    (x.valid.slot_action x.common x.linked g (x.owner k)) k.modNat
  rw [he] at hm
  have hr := x.row_apply g (x.owner k)
  rw [owner,x.num.apply_symm_apply] at hr
  change (x.motion.marks (x.q g) k).val = _
  rw [hm,hr]
  rfl

end Layer

namespace Control

variable {α β : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)

include h


theorem mark_value (g : ∀ i, (x i).X.H) (hg : Scan.Table Γ (fun i => (x i).X.cover (g i)))
    (k : ∀ i, Fin ((x i).size * (x i).width)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((x i).markMap (g i) (k i)).val) := by
  let a := fun i => (x i).owner (k i)
  let b := fun i => (x i).perm (g i) (a i)
  have ht := h.row g hg
  have hd := Atom.Prime.divide hk h.width
  have hr : Num Γ (fun i => (k i).modNat.val) :=
    (hk.sub (h.width.mul hd)).congr (fun _ => Nat.mod_eq_sub_mul_div.symm)
  have ha := (hd.add (Num.const Γ 1)).congr (fun i => ((x i).owner_code (k i)).symm)
  have hy := ht.apply (j := fun i => (k i).divNat) hd
  have hb : Num Γ (fun i => (x i).X.code (b i)) := by
    apply (hy.add (Num.const Γ 1)).congr
    intro i
    dsimp only [a,b]
    rw [(x i).target_code,Layer.owner,(x i).num.apply_symm_apply]
  have hp : Heavy.PassData Γ (fun i => (x i).X.onKernel (h.mask i))
      (fun i => (x i).board (a i)) (fun i => (x i).board (b i))
      (fun i => (x i).pass (g i) (a i)) (fun i => (x i).X.cover (g i))
      (fun i => (x i).d) :=
    ⟨h.ready a ha,h.ready b hb,hg,fun i => (x i).conjugate (g i) (h.mask i) (a i)⟩
  have hz := hp.stretch (w := fun i => (x i).width)
    (fun i => (x i).valid.mark_le (x i).accepted (b i)) (fun i => (k i).modNat) hr
  exact (hz.add (h.width.mul hy)).congr (fun i => ((x i).mark_value (g i) (k i)).symm)

theorem mark (g : ∀ i, (x i).X.H) (hg : Scan.Table Γ (fun i => (x i).X.cover (g i))) :
    Scan.Table Γ (fun i => (x i).markMap (g i)) := by
  let n := fun i => (x i).size * (x i).width
  exact Scan.table (h.size.mul h.width) ((h.liftFin n).mark_value (fun z => g z.1)
    (hg.liftFin n) Sigma.snd (Num.finIndex Γ n))

theorem marks (l : ∀ i, List (x i).X.H)
    (hl : PermList Γ (fun i => (l i).map (x i).X.cover)) :
    PermList Γ (fun i => (l i).map (x i).markMap) := by
  let n := fun i => (l i).length
  apply Atom.Probe.mapTables (l := l) (fun i => (x i).markMap)
    (Atom.Probe.count (l := l) (f := fun i => (x i).X.cover) hl)
  exact (h.liftFin n).mark (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := fun i => (x i).X.cover) hl h.data.degree)

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM

