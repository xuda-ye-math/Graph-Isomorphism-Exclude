module

public import Isomorphism.LogSquared.CoordinateRAM.ZeroForm

@[expose] public section

/-! # Select the first nonzero covector in list order, with the specified zero default -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine
variable {s t : ∀ i, List (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

variable [∀ i, DecidableEq (Dual (K i) (V i))]

theorem FormList.firstHit (w : FormList Γ c b s) (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (hit : ∀ i, (s i).find? (fun y => decide (y ≠ 0)) = some (x i)) :
    Entries Γ c b x := by
  let q := fun i (z : Dual (K i) (V i)) => decide (z ≠ 0)
  let m := fun i => (s i).length
  have u : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have test : Num (Γ.bindFin m) (fun z => bit (q z.1 ((s z.1).get z.2) = true)) := by
    have g : Entries (Γ.bindFin m) (fun z => c z.1) (fun z => b z.1)
        (fun z => (s z.1).get z.2) := by
      intro β Δ e v j hj
      exact w.grid _ (chain u v) (fun z => (e z).2) j ((Num.finIndex Γ m).weaken v) hj
    apply (bit_not (Entries.isZero (@g) (hc.weaken u) (hn.weaken u))).congr
    intro z
    simp only [q,decide_eq_true_eq,ne_eq]
  obtain ⟨j,hj,eq⟩ := Image.find_some (l := s) (q := q) w.count test hit
  rw [← (show (fun i => (s i).get (j i)) = x from funext eq)]
  intro β Δ e v r hr
  exact w.grid e v (fun z => j (e z)) r (hj.weaken v) hr

theorem FormList.firstValue (w : FormList Γ c b s) (hc : Nonunit.Visible Γ c) (hn : Num Γ n) :
    Entries Γ c b (fun i => ((s i).find? (fun y => decide (y ≠ 0))).getD 0) := by
  intro β Δ e v j hj
  let P := fun z => ∀ y ∈ s (e z), y = 0
  apply cases_word (P := P) ((w.vanish hc hn).weaken v)
  · apply (Word.reindex (hc.weaken v).zero (@Subtype.val β P)).congr
    intro z
    have hz : (s (e z.val)).find? (fun y => decide (y ≠ 0)) = none :=
      List.find?_eq_none.mpr fun y hy => by simp [z.property y hy]
    dsimp only [Function.comp_apply]
    rw [hz]
    rfl
  · let f := @Subtype.val β (fun z => ¬ P z)
    have t : Inclusion Δ (Δ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    have u := chain v t
    let X := fun z => ((s (e (f z))).find? (fun y => decide (y ≠ 0))).getD 0
    have he (z) : (s (e (f z))).find? (fun y => decide (y ≠ 0)) = some (X z) := by
      unfold X
      cases h : (s (e (f z))).find? (fun y => decide (y ≠ 0)) with
      | some y => rfl
      | none =>
        apply False.elim
        apply z.property
        intro y hy
        by_contra hne
        exact List.find?_eq_none.mp h y hy (decide_eq_true hne)
    exact (w.pull u).firstHit (x := X) (hc.weaken u) (hn.weaken u) he
      (Δ := Δ.reindex f) id ⟨id,fun _ _ => rfl⟩ (fun z => j (f z)) (hj.weaken t)

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
