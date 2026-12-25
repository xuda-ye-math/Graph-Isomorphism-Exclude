module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Aligned

@[expose] public section

/-!
# A single row of simultaneous ideal tests

Index the diagonal by all child labels. Entries outside the chosen
base row are zero. The movement x within that row can be used in
place of h whenever they agree on the children of the row.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

open GI.Auxiliary.SingleExponential.Operators Ideals Subfields

namespace IdealRows

section Alignment

variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (M : Motion F ρ C) {i j k : I} {r g h t : G}

theorem rebase_cast {j' k' : I} (a : ρ.act i r = j) (b : ρ.act j g = k)
    (p : ρ.act i h = i) (d : ρ.act i t = k) (s : (C i)ˣ) (eq : r * g = h * t)
    (hs : M.pull p = inner F s) (u : (C j)ˣ) (ej : j' = j) (ek : k' = k)
    (a' : ρ.act i r = j') (b' : ρ.act j' g = k') (d' : ρ.act i t = k')
    (U : Ideal (C j')) (V : Ideal (C k')) :
    Maps (U.restrictScalars F) (V.restrictScalars F)
      (carry (M.pull b') (eqUnit (F := F) ej.symm u)) ↔
      ∀ x, x ∈ transported (M.pull a') U ↔
        x * (adjust M a b p d s u).val ∈ transported (M.pull d') V := by
  subst j' k'
  exact rebase M a b p d s eq hs u U V

end Alignment

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    {Y : Type} {τ : RightAction G Y} {center : Y → I}
    (L : Level M σ c τ center)

variable (o : Y) (A : ∀ z, Ideal (C (c z)))

theorem place (r : G) (z : Z) (hz : z ∈ L.mem o) : ρ.act (center o) r = c (σ.act z r) :=
  (L.step o r).trans (L.fiber _ _ (L.act_mem o r z hz)).symm

open Classical in
def row (r : G) (z : Z) : Ideal (C (center o)) :=
  if hz : z ∈ L.mem o then transported (M.pull (place L o r z hz)) (A (σ.act z r)) else ⊥

theorem at_row (r : G) (z : Z) (hz : z ∈ L.mem o) :
    row L o A r z = transported (M.pull (place L o r z hz)) (A (σ.act z r)) := by
  rw [row,dite_eq_left hz]

theorem off_row (r : G) (z : Z) (hz : z ∉ L.mem o) : row L o A r z = ⊥ := by
  rw [row,dite_eq_right hz]

variable [∀ i, Finite (C i)] (D : Leaves M σ c)
    (hp : ∀ z, radicalAlgebra (D.K z) ≠ ⊤)

theorem match_leaf {i j k : I} {r g h t : G}
    (a : ρ.act i r = j) (b : ρ.act j g = k) (p : ρ.act i h = i) (d : ρ.act i t = k)
    (s : (C i)ˣ) (eq : r * g = h * t) (hs : M.pull p = inner F s)
    (u : (C j)ˣ) (z w : Z) (e : σ.act z g = w) (ej : c z = j) (ek : c w = k)
    (a' : ρ.act i r = c z) (d' : ρ.act i t = c w) :
    eqUnit (F := F) ej.symm u ∈ (radicalLeaves D hp).T z g ↔
      ∀ x, x ∈ transported (M.pull a') (source D z) ↔
        x * (adjust M a b p d s u).val ∈ transported (M.pull d') (target D w) := by
  subst w
  rw [target_iff]
  exact rebase_cast M a b p d s eq hs u ej ek a' (D.step z g) d' _ _

variable [Finite F] [∀ i, IsSimpleRing (C i)]

theorem match_row {r g h t x : G} {y : Y} (hr : τ.act o r = y) (hx : τ.act o x = o)
    (eq : r * g = h * t) (hh : h ∈ fieldStab M (center o))
    (acts : ∀ z ∈ L.mem o, σ.act z h = σ.act z x) :
    (∃ u, L.nodeTarget (radicalLeaves D hp) y g u) ↔
      ∃ v : (C (center o))ˣ, ∀ z w, w ∈ row L o (source D) r z ↔
        w * v.val ∈ row L o (target D) t (σ.act z x) := by
  have p : ρ.act (center o) h = center o := fieldStab_le M _ hh
  obtain ⟨s,hs⟩ := field_inner M hh p
  have a : ρ.act (center o) r = center y := (L.step o r).trans (congrArg center hr)
  let b := L.step y g
  have d : ρ.act (center o) t = center (τ.act y g) := by
    rw [← p,← ρ.act_mul,← eq]
    exact chain a b
  have key (u : (C (center y))ˣ) (z : Z) (hz : z ∈ L.mem o) :
      eqUnit (F := F) (L.fiber y _ (hr ▸ L.act_mem o r z hz)).symm u ∈
        (radicalLeaves D hp).T (σ.act z r) g ↔
      ∀ w, w ∈ row L o (source D) r z ↔
        w * (adjust M a b p d s u).val ∈ row L o (target D) t (σ.act z x) := by
    have hv : σ.act z x ∈ L.mem o := hx ▸ L.act_mem o x z hz
    have e : σ.act (σ.act z r) g = σ.act (σ.act z x) t := by
      rw [← σ.act_mul,eq,σ.act_mul,acts z hz]
    have ej := L.fiber y (σ.act z r) (hr ▸ L.act_mem o r z hz)
    have ek := L.fiber (τ.act y g) (σ.act (σ.act z x) t)
      (e ▸ L.act_mem y g _ (hr ▸ L.act_mem o r z hz))
    rw [at_row _ _ _ _ _ hz, at_row _ _ _ _ _ hv]
    exact match_leaf D hp a b p d s eq hs u _ _ e ej ek _ _
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨adjust M a b p d s u,fun z => ?_⟩
    by_cases hz : z ∈ L.mem o
    · exact (key u z hz).mp (hu _ (hr ▸ L.act_mem o r z hz))
    have hv : σ.act z x ∉ L.mem o := fun h => hz ((L.act_mem_iff o x z).mp (hx.symm ▸ h))
    intro w
    rw [off_row _ _ _ _ _ hz,off_row _ _ _ _ _ hv,Ideal.mem_bot,Ideal.mem_bot]
    refine ⟨fun e => by rw [e,zero_mul],fun e => ?_⟩
    rw [← Units.mul_inv_cancel_right w (adjust M a b p d s u),e,zero_mul]
  rintro ⟨v,hv⟩
  obtain ⟨u,rfl⟩ := onto M a b p d s v
  refine ⟨u,fun w hw => ?_⟩
  obtain ⟨z,rfl⟩ : ∃ z, w = σ.act z r := ⟨_,(σ.inv_act w r).symm⟩
  exact (key u z ((L.act_mem_iff o r z).mp (hr.symm ▸ hw))).mpr (hv z)

end IdealRows

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
