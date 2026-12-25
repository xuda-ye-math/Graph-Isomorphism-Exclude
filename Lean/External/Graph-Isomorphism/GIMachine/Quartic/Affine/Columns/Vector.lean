module

public import GIMachine.Quartic.Affine.Spectral.Arithmetic

@[expose] public section

/-!
# Applying a displayed operator to a vector

The list of ambient indices need not be the canonical finite order.
Sum the product in this actual list. Completeness and injectivity
identify the sum with the relevant coordinate of the image.
-/

noncomputable section

namespace GI.RAM.Quartic.Columns

open Formula Module GI.FiniteAlgebra Elimination Spectral
open GI.Vector.Coordinates.Decompose.Effective

section

variable {K R U : Type} [Field K] [AddCommGroup U] [Module K U]
    [Fintype R] [DecidableEq R]

theorem sum_entry (a : Basis R K U) (rs : List R) (h : Listing rs)
    (T : End K U) (z : U) (r : R) :
    (∑ j : Fin rs.length, LinearMap.toMatrixAlgEquiv a T r (rs.get j) *
      a.repr z (rs.get j)) = a.repr (T z) r := by
  have onto : Function.Surjective rs.get := fun i => List.mem_iff_get.mp (h.full i)
  have inj : Function.Injective rs.get := fun _ _ => h.nodup.get_inj_iff.mp
  trans ∑ i, LinearMap.toMatrixAlgEquiv a T r i * a.repr z i
  · exact Fintype.sum_equiv (Equiv.ofBijective rs.get ⟨inj,onto⟩)
      (fun j => LinearMap.toMatrixAlgEquiv a T r (rs.get j) * a.repr z (rs.get j))
      (fun i => LinearMap.toMatrixAlgEquiv a T r i * a.repr z i) (fun _ => rfl)
  have e := congrArg (fun x => a.coord r (T x)) (a.sum_repr z)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  apply Eq.trans _ e
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm,LinearMap.toMatrixAlgEquiv_apply];rfl

end

variable {α : Type} {Γ : Context α} {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {U R : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (K i) (U i)]
    {a : ∀ i, Basis (R i) (K i) (U i)} {rs : ∀ i, List (R i)}
    {z : ∀ i, U i}

def Vector (Γ : Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (a : ∀ i, Basis (R i) (K i) (U i)) (rs : ∀ i, List (R i)) (z : ∀ i, U i) : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ r : ∀ w, R (e w), At Δ (fun w => rs (e w)) r →
      Word Δ (fun w => row (Coordinates.fromBasis (b (e w))).tests
        ((a (e w)).repr (z (e w)) (r w)))

namespace Vector

theorem weaken (h : Vector Γ b a rs z) {β : Type} {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) :
    Vector Δ (fun w => b (e w)) (fun w => a (e w)) (fun w => rs (e w)) (fun w => z (e w)) := by
  intro γ Θ f nxt
  exact h (e := e ∘ f) ⟨nxt.port ∘ inc.port,fun i w =>
    (nxt.value (inc.port i) w).trans (inc.value i (f w))⟩

variable [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    {T : ∀ i, End (K i) (U i)} (v : Nonunit.Visible Γ b)
    (n : Num Γ (fun i => (rs i).length)) (ord : ∀ i, Listing (rs i))

include v n ord

theorem applied (h : Vector Γ b a rs z)
    (ht : Spectral.Table Γ b rs (fun i => LinearMap.toMatrixAlgEquiv (a i) (T i)))
    {r : ∀ i, R i} (hr : At Γ rs r) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests
      ((a i).repr (T i (z i)) (r i))) := by
  let m := fun i => (rs i).length
  let j := fun w : Σ i, Fin (m i) => (rs w.1).get w.2
  have hj : At (Γ.bindFin m) (fun w => rs w.1) j :=
    ⟨Sigma.snd,Num.finIndex Γ m,fun _ => rfl⟩
  let M := fun i => LinearMap.toMatrixAlgEquiv (a i) (T i)
  have f := v.liftFin m
  have x := Spectral.Table.entry (Γ := Γ.bindFin m) (rs := fun w => rs w.1)
    (r := fun w => r w.1) (s := j) (A := fun w => M w.1)
    (ht.liftFin m) f (n.liftFin m) (hr.liftFin m) hj
  have y := h (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ j hj
  have prod := f.mul (fun w => M w.1 (r w.1) (j w))
    (fun w => (a w.1).repr (z w.1) (j w)) x y
  have ans := Factor.field_sum (Γ := Γ) (n := m) v n
    (fun i t => M i (r i) ((rs i).get t) * (a i).repr (z i) ((rs i).get t)) prod
  exact ans.congr fun i => congrArg (row (Coordinates.fromBasis (b i)).tests)
    (sum_entry (a i) (rs i) (ord i) (T i) (z i) (r i))

theorem transform (h : Vector Γ b a rs z)
    (ht : Spectral.Table Γ b rs (fun i => LinearMap.toMatrixAlgEquiv (a i) (T i))) :
    Vector Γ b a rs (fun i => T i (z i)) := by
  intro β Δ e inc r hr
  exact applied (a := fun w => a (e w)) (z := fun w => z (e w)) (T := fun w => T (e w))
    (v.weaken inc) (n.weaken inc) (fun w => ord (e w)) (weaken h inc) (ht.weaken inc) hr

end Vector
end GI.RAM.Quartic.Columns
