module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Regions
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Samples
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Support

@[expose] public section

/-!
# The independence test as an actual branch

A trial compares the two forward actions on each point of the fiber.
Checking all points with a membership guard works even for empty
fibers. Only the kernel generators produced by the prescribed lift
are used, so the check agrees with the Boolean in the route.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

variable {α β : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {t : ∀ i, Linked.Input (d i) (m i) (s i) (k i) (n i) (G i) (Q i)}

namespace Data

variable (h : Data Γ t)
include h

open First.Quartic.LabelScheme (bit_forall)

theorem agrees (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (t i).cover (g i))) :
    Num Γ (fun i => bit (∀ z ∈ (t i).S.fiber (j i),
      (t i).S.points.act z ((t i).adjust (j i) (g i)) = (t i).S.points.act z (g i))) := by
  let e := fun i => (t i).adjust (j i) (g i)
  have he := (h.pointAction.element e (h.adjust j hj g hg)).inv h.pointCount
  have hu := (h.pointAction.element g hg).inv h.pointCount
  have hz := Num.finIndex Γ n
  have hs := (h.liftFin n).incidenceAt (fun y => j y.1) Sigma.snd (hj.liftFin n) hz
  have ht := sameIndex
    (i := fun z : Σ i, Fin (n i) => ((t z.1).S.points.toPerm (e z.1))⁻¹ z.2)
    (j := fun z => ((t z.1).S.points.toPerm (g z.1))⁻¹ z.2)
    ((he.liftFin n).apply (j := Sigma.snd) hz) ((hu.liftFin n).apply (j := Sigma.snd) hz)
  apply bit_forall h.pointCount
  apply (bit_not (bit_and hs (bit_not ht))).congr
  intro z
  simp only [e,RightAction.inv_toPerm_apply,(t z.1).incidence_eq,not_and,not_not]

theorem tests (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit (∀ g ∈ ((t i).lift (t i).generators).kernel,
      ∀ z ∈ (t i).S.fiber (j i),
      (t i).S.points.act z ((t i).adjust (j i) g) = (t i).S.points.act z g)) := by
  let l := fun i => ((t i).lift (t i).generators).kernel
  let a := fun i => (l i).length
  have hw := h.liftKernel (fun i => (t i).generators) h.cover
  apply every (l := l) (hw.count.congr fun _ => List.length_map _)
  exact (h.liftFin a).agrees (fun z => j z.1) (hj.liftFin a) (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := fun i => (t i).cover) hw h.degree)

theorem test : Num Γ (fun i => bit ((t i).test = true)) := by
  apply (bit_forall (q := fun i j => ∀ g ∈ ((t i).lift (t i).generators).kernel,
    ∀ z ∈ (t i).S.fiber j, (t i).S.points.act z ((t i).adjust j g) =
      (t i).S.points.act z g) h.rowCount
    ((h.liftFin k).tests Sigma.snd (Num.finIndex Γ k))).congr
  intro i
  simp only [Linked.Input.test,List.all_eq_true,List.mem_finRange,forall_true_left,
    decide_eq_true_eq,(t i).mem_points]

end Data

variable {x : ∀ i, Linked.Paired (d i) (m i) (s i) (k i) (n i) (G i) (Q i)}

theorem PairData.test (h : PairData Γ x) : Num Γ (fun i => bit ((x i).test = true)) :=
  h.sides.regather.test

end GI.RAM.Quartic.Focus

