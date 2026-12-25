module

public import GIMachine.First.Atom.General.Orbits.Last
public import GIMachine.First.Atom.Probe.Orbit
public import GIMachine.First.Atom.Number
public import GITheory.Group.Services.Search.OrbitKernel

@[expose] public section

/-!
# Testing orbit equality on a numbered domain

A pair is related when a permutation in the original breadth-first
list sends the first point to the second. The kernel homomorphism is
used only in the correctness proof.
-/

noncomputable section

namespace GI.RAM.First.Atom.General.Orbits

open Formula Image

variable {α : Type} {Γ : Context α}

theorem witness {m : α → ℕ} (hm : Num Γ m) (p : ∀ a, Fin (m a) → Prop)
    (hp : Num (Γ.bindFin m) (fun z => bit (p z.1 z.2))) :
    Num Γ (fun a => bit (∃ i, p a i)) := by
  apply (bit_not (bit_isZero (Num.sumFin hm (f := fun a i => bit (p a i)) hp))).congr
  intro a
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

section Classes

variable (v : View) {T : Type} [Group T] (φ : v.G →* T) (t : List v.G)
  (ht : listGroup t = φ.ker)

def label (i : Fin v.n) : Quotient (v.D.orbits φ t ht).r :=
  Quotient.mk _ (v.e.symm i)

theorem class_list :
    List.ofFn (label v φ t ht) = v.D.points.map (Quotient.mk (v.D.orbits φ t ht).r) := by
  rw [List.ofFn_eq_map,← v.order,List.map_map]
  simp only [Function.comp_def,label,Equiv.symm_apply_apply]

theorem same (i j : Fin v.n) :
    label v φ t ht i = label v φ t ht j ↔
      ∃ k : Fin (Sift.orbitReps v.D.ρ (v.e.symm i) t).length,
        (v.e (v.D.ρ.act (v.e.symm i) ((Sift.orbitReps v.D.ρ (v.e.symm i) t).get k))).val =
          j.val := by
  rw [label,label,Quotient.eq]
  change (∃ g ∈ φ.ker, v.D.ρ.act (v.e.symm i) g = v.e.symm j) ↔ _
  rw [← ht]
  constructor
  · rintro ⟨g,hg,he⟩
    obtain ⟨u,hu,hu'⟩ := Sift.orbitReps_complete v.D.ρ (v.e.symm i) t hg
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hu
    refine ⟨k,?_⟩
    rw [hu',he,Equiv.apply_symm_apply]
  rintro ⟨k,hk⟩
  refine ⟨_,Sift.orbitReps_inside _ _ _ _ (List.get_mem _ k),v.e.injective ?_⟩
  rw [Equiv.apply_symm_apply]
  exact Fin.ext hk

end Classes

variable (v : α → View) {T : α → Type} [∀ a, Group (T a)]
    (φ : ∀ a, (v a).G →* T a) (t : ∀ a, List (v a).G)
    (ht : ∀ a, listGroup (t a) = (φ a).ker)
    (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (t a).map (v a).act))

include hn hg in
theorem equal (i j : ∀ a, Fin (v a).n) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit (label (v a) (φ a) (t a) (ht a) (i a) =
        label (v a) (φ a) (t a) (ht a) (j a))) := by
  let x := fun a => (v a).e.symm (i a)
  let l := fun a => Sift.orbitReps (v a).D.ρ (x a) (t a)
  let m := fun a => (l a).length
  have hx : Num Γ (fun a => ((v a).e (x a)).val) :=
    hi.congr (fun a => by rw [show x a = _ from rfl,Equiv.apply_symm_apply])
  have hl := Probe.orbit v t x hn hg hx
  have hm := Probe.length v l hl
  have h := Probe.move (fun z : Σ a, Fin (m a) => v z.1) (fun z => x z.1)
    (fun z => (l z.1).get z.2) (hn.liftFin m) (hx.liftFin m) (Probe.read v l hn hl)
  apply Num.congr (witness hm (fun a k =>
    ((v a).e ((v a).D.ρ.act (x a) ((l a).get k))).val = (j a).val) ?_)
  · intro a
    rw [same]
  apply (h.iteEq (hj.liftFin m) (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

end GI.RAM.First.Atom.General.Orbits
