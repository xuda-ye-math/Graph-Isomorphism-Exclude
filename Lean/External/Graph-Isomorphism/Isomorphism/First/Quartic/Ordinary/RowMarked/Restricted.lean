module

public import Isomorphism.First.Quartic.Ordinary.RowMatch.Restore
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Probe

@[expose] public section

/-!
# Reading a single marked fiber

The row stabilizer acts on points of that fiber and fixes its complement.
The source and the translated target both vanish on this complement.
A transporter is used only through its action on the point domain.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d m s k n a : α → ℕ}
    {G Q B : α → Type} [∀ b, Group (G b)] [∀ b, Group (Q b)]
    {t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b)}

namespace Data

variable (h : Data Γ t) (i : ∀ b, Fin (k b)) (hi : Num Γ (fun b => (i b).val))
include h hi

theorem inFiber (x : ∀ b, Fin (n b)) (hx : Num Γ (fun b => (x b).val)) :
    Num Γ (fun b => bit (x b ∈ (t b).S.fiber (i b))) :=
  (h.incidenceAt i x hi hx).congr fun b => congrArg bit (propext ((t b).incidence_eq _ _))

theorem focused (g : ∀ b, (t b).S.isotropy (i b))
    (hg : Scan.Table Γ (fun b => (t b).cover (g b).val)) :
    Scan.Table Γ (fun b => ((t b).S.focused (i b)).toPerm (g b)) := by
  have hy := h.pointAction.element (fun b => (g b).val) hg
  have hx := Num.finIndex Γ n
  have hf := (h.liftFin n).inFiber (fun z => i z.1) (hi.liftFin n) Sigma.snd hx
  apply Scan.table h.pointCount
  apply (hf.iteEq (Num.const _ 1) ((hy.liftFin n).apply (j := Sigma.snd) hx) hx).congr
  intro z
  simp only [RightAction.toPerm_apply,bit_eq]
  by_cases e : z.2 ∈ (t z.1).S.fiber (i z.1)
  · rw [ite_eq_left e,System.focused_inside _ _ _ e]
    rfl
  rw [ite_eq_right e,System.focused_outside _ _ _ e]

theorem focusedList :
    PermList Γ (fun b => ((t b).subgroupGens (i b)).map ((t b).S.focused (i b)).toPerm) := by
  let l := fun b => (t b).subgroupGens (i b)
  let v := fun b (g : (t b).S.isotropy (i b)) => (t b).cover g.val
  let u := fun b => (l b).length
  have hw := h.subgroupGens i hi
  apply Atom.Probe.mapTables (l := l) (fun b => ((t b).S.focused (i b)).toPerm)
    (hw.count.congr fun _ => List.length_map _)
  exact (h.liftFin u).focused (fun z => i z.1) (hi.liftFin u) (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := v) hw h.degree)

theorem masked : Word Γ (fun b => List.ofFn ((t b).S.masked (t b).source (i b))) := by
  have hx := Num.finIndex Γ n
  have hf := (h.liftFin n).inFiber (fun z => i z.1) (hi.liftFin n) Sigma.snd hx
  have hs := letter (f := fun z : Σ b, Fin (n b) => (t z.1).source) (h.source.liftFin n)
    Sigma.snd hx
  apply letters h.pointCount
  apply (bit_and hf hs).congr
  intro z
  simp [System.masked]

theorem shifted (g : ∀ b, G b) (hg : Scan.Table Γ (fun b => (t b).cover (g b))) :
    Word Γ (fun b => List.ofFn ((t b).S.shifted (t b).target (i b) (g b))) := by
  have hx := Num.finIndex Γ n
  have hf := (h.liftFin n).inFiber (fun z => i z.1) (hi.liftFin n) Sigma.snd hx
  have hy := (h.pointAction.element g hg).inv h.pointCount
  have hs := letter (f := fun z : Σ b, Fin (n b) => (t z.1).target) (h.target.liftFin n)
    (fun z => ((t z.1).S.points.toPerm (g z.1))⁻¹ z.2)
    ((hy.liftFin n).apply (j := Sigma.snd) hx)
  apply letters h.pointCount
  apply (bit_and hf hs).congr
  intro z
  simp [System.shifted,System.masked,RightAction.inv_toPerm_apply]

end Data

end GI.RAM.Quartic.Focus

