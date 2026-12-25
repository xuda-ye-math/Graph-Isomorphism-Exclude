module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Interval
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Remainder
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Pivot

@[expose] public section

/-!
# The exact pivot of the elementary section

The candidate must leave a remainder spanned by the tail. A
dependent generator always uses the zero candidate. The two
membership tests use the fixed ambient action and denominator.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

open scoped IsMulCommutative GI.Vector.Affine.Frame.Chief.Elementary

variable {α β : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}
    {B : ∀ i, (M i).NormalNode}
    {e : ∀ i, Elementary (M i) (B i)}

namespace Interval

variable (h : Interval (M := M) (B := B) Γ u e)
include h

omit h [∀ i, DecidableEq (P i)] in
theorem handles_map (i : α) : (e i).handles.map (e i).upper.group.subtype = (e i).upper.gens :=
  GI.Service.liftList_map _ _ _

theorem count : Num Γ (fun i => (e i).handles.length) := by
  apply h.upper.count.congr
  intro i
  rw [List.length_map,← handles_map (e := e) i,List.length_map]

theorem handle_list :
    PermList Γ (fun i => (e i).handles.map ((u i).comp (e i).upper.group.subtype)) := by
  apply Word.congr h.upper
  intro i
  dsimp only
  rw [← handles_map (e := e) i,List.map_map]
  rfl

variable (j : ∀ i, Fin (e i).handles.length) (hj : Num Γ (fun i => (j i).val))
include hj

theorem handle :
    Scan.Table Γ (fun i => u i ((e i).handles.get (j i)).val) :=
  Atom.Probe.get (l := fun i => (e i).handles)
    (f := fun i => (u i).comp (e i).upper.group.subtype) h.handle_list h.degree (i := j) hj

theorem tail :
    PermList Γ (fun i => (((e i).handles.drop ((j i).val+1)).map (e i).upper.group.subtype ++
      (B i).gens).map (u i)) := by
  have ht := Solvable.dropList h.degree h.upper (hj.add (Num.const Γ 1)) (by
    intro i
    rw [List.length_map,← handles_map (e := e) i,List.length_map]
    exact (j i).isLt)
  apply Word.congr (ht.append h.lower)
  intro i
  simp only [List.map_append,List.map_drop,handles_map (e := e)]

variable (g : ∀ i, (M i).G) (z : ∀ i, (e i).V)
    (hz : ∀ i, QuotientGroup.mk' (B i).group (g i) = (z i).toMul.val)
include hz

theorem pivot (hr : Scan.Table Γ (fun i =>
    u i ((e i).remainderLift (g i) (z i) (j i).val))) :
    Num Γ (fun i => ((e i).coordinate (z i) (j i).val).val) := by
  let q := fun i => (e i).q
  let r := fun i => (e i).remainderLift (g i) (z i) (j i).val
  let x := fun i => ((e i).handles.get (j i)).val
  let l := fun i => ((e i).handles.drop ((j i).val+1)).map (e i).upper.group.subtype ++ (B i).gens
  let y := fun w : Σ i, Fin (q i) => r w.1 * (x w.1 ^ w.2.val)⁻¹
  have hx := h.handle j hj
  have hl := h.tail j hj
  have red := h.toBase.member l x hl hx
  have hd := h.degree.liftFin q
  have hk := Num.finIndex Γ q
  have ht := (hr.liftFin q).mul (((hx.liftFin q).power hd hk).inv hd) hd
  have hy : Scan.Table (Γ.bindFin q) (fun w => u w.1 (y w)) := by
    apply Word.congr ht
    intro w
    simp only [y,r,x,map_mul,map_inv,map_pow]
  have hm := (h.toBase.liftFin q).member (fun w => l w.1) y (hl.liftFin q) hy
  apply Solvable.uniqueValue h.prime (fun i => ZMod.val_lt _)
  apply (bit_and hm (Solvable.implication (red.liftFin q) (bit_isZero hk))).congr
  intro w
  exact congrArg bit (propext ((e w.1).coordinate_test (z w.1) (g w.1) (hz w.1) (j w.1) w.2))

end Interval
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

