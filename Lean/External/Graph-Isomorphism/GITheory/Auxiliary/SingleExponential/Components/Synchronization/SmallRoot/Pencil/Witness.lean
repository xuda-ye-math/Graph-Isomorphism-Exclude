module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Place
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Natural

@[expose] public section

/-!
# Pulling back tests from an occurrence

A witness compares two original centers, yet its test takes place in
the one base algebra. Covariance lets the initial occurrence change,
including at the middle point when two witnesses are composed.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module


variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {b i j k : I} {g h : G}
variable {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}
    {L : Place M b α o t}
variable {K V : Type} [Field K] [Algebra K (C b)] [Algebra F K] [IsScalarTower F K (C b)]
    [AddCommGroup V] [Module K V]
    {P : Anchor (Coefficients.constant (K := K) (G := α.stabilizer o) (C := C b)) V}
    {Q : Question P} {X Y Z : Fin m → V}

section

variable (L Q X Y)

def Accepted (p : Occurrence ρ b t i) (e : ρ.act i g = j) (u : (C i)ˣ) : Prop :=
  ∃ s, Aligned M p.atCenter e (L.next p e).atCenter u s ∧
    Q.test (X p.idx) (Y (α.act p.idx g)) (L.name p.idx g) s

def algebra (p : Occurrence ρ b t i) : Subalgebra F (C i) :=
  ((Q.D (X p.idx)).restrictScalars F).comap (M.pull p.atCenter).toAlgHom

theorem mem_algebra (p : Occurrence ρ b t i) (x : C i) :
    x ∈ algebra (M := M) Q X p ↔ M.pull p.atCenter x ∈ Q.D (X p.idx) := Iff.rfl

structure Covariant : Prop where
  central : ∀ u, Subalgebra.center F (C b) ≤ (Q.D (X u)).restrictScalars F
  change : ∀ {i} (p q : Occurrence ρ b t i), algebra (M := M) Q X p ≤ algebra (M := M) Q X q
  source : ∀ {i j g} (p q : Occurrence ρ b t i) (e : ρ.act i g = j) (u : (C i)ˣ),
    Accepted L Q X X p e u → Accepted L Q X X q e u
  target : ∀ {i} (p q : Occurrence ρ b t i) (u : (C i)ˣ),
    Accepted L Q X Y p (ρ.act_one i) u → Accepted L Q X Y q (ρ.act_one i) u

end

namespace Accepted

variable {p : Occurrence ρ b t i} {e : ρ.act i g = j}
    {u v : (C i)ˣ}

theorem ratio (h : Covariant L Q X Z) (hu : Accepted L Q X Y p e u)
    (hv : Accepted L Q X Y p e v) : (u*v⁻¹).val ∈ algebra (M := M) Q X p := by
  obtain ⟨s,hs,ts⟩ := hu
  obtain ⟨w,hw,tw⟩ := hv
  exact hs.ratio hw _ (h.central p.idx) ((Q.ratio tw).mp ts)

omit [Algebra F K] [IsScalarTower F K (C b)] in
theorem identity (L : Place M b α o t) (Q : Question P) (X : Fin m → V)
    (p : Occurrence ρ b t i) : Accepted L Q X X p (ρ.act_one i) (M.unit i) := by
  have he : L.next p (ρ.act_one i) = p := by
    unfold Place.next
    simp only [α.act_one]
  refine ⟨1, ?_, ?_⟩
  · exact Eq.mpr (congrArg (fun q : Occurrence ρ b t i =>
      Aligned M p.atCenter (ρ.act_one i) q.atCenter (M.unit i) 1) he) (Aligned.identity _ _)
  · rw [Place.name,L.chart.one,α.act_one]
    exact Q.one _

omit [Algebra F K] [IsScalarTower F K (C b)] in
theorem product {a : ρ.act j h = k} {w : (C j)ˣ}
    (hu : Accepted L Q X Y p e u) (hw : Accepted L Q Y Z (L.next p e) a w) :
    Accepted L Q X Z p (chain e a) (M.mul e a u w) := by
  obtain ⟨s,hs,ts⟩ := hu
  obtain ⟨d,hd,td⟩ := hw
  refine ⟨s*d, ?_, ?_⟩
  · have he : L.next p (chain e a) = L.next (L.next p e) a := by
      unfold Place.next
      simp only [α.act_mul]
    exact Eq.mpr (congrArg (fun q : Occurrence ρ b t k =>
      Aligned M p.atCenter (chain e a) q.atCenter (M.mul e a u w) (s*d)) he) (hs.product hd)
  rw [Place.name,L.chart.mul,α.act_mul]
  exact Q.times ts td

theorem normal (h : Covariant L Q X Y) (hu : Accepted L Q X X p e u)
    (q : Occurrence ρ b t j) (x : C j) :
    x ∈ algebra (M := M) Q X q ↔ carry (M.pull e) u x ∈ algebra (M := M) Q X p := by
  obtain ⟨s,hs,ts⟩ := hu
  rw [le_antisymm (h.change q (L.next p e)) (h.change _ q),mem_algebra,mem_algebra,hs]
  exact Q.pullback ts _

end Accepted

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
