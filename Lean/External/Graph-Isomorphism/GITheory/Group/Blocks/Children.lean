module

public import GITheory.Group.Blocks.Transfer

@[expose] public section

/-!
# Primitive actions on the children of every large block

The simultaneous maximal refinement induces a maximal proper
invariant relation inside each large block. Inside a small block
the indiscrete relation is admissible, so no split occurs.
-/

namespace GI.Service.Partition

variable {G X : Type*} [Group G] {D : Domain G X}
    {P Q : Partition D} {x : X} {U : Setoid (P.Block x)}
    (hi : (P.internal x).Invariant U) (hl : Q.r ≤ P.r)
    (he : P.trace Q x ≤ U)

theorem transfer_invariant : D.ρ.Invariant (transfer hi hl he) := by
  intro y z h a
  rcases h with h|⟨g,h⟩
  · exact .inl (Q.invariant h a)
  refine .inr ⟨a⁻¹ * g,?_⟩
  unfold Compare
  simp only [D.ρ.act_mul,D.ρ.act_inv]
  exact h

theorem compare_one (y z : P.Block x) : Compare U y.val z.val 1 ↔ U y z := by
  simp [Compare,y.property,z.property]

theorem transfer_trace (y z : P.Block x) :
    transfer hi hl he y.val z.val ↔ U y z := by
  constructor
  · intro h
    exact (compare_one y z).mp (Joined.move hi hl he h (by simpa using y.property))
  exact fun h => .inr ⟨1,(compare_one y z).mpr h⟩

variable [Fintype X]

theorem transfer_admissible (ha : P.Admissible Q.r) (hu : P.Large x → U ≠ ⊤) :
    P.Admissible (transfer hi hl he) := by
  constructor
  · intro y z h
    rcases h with h|⟨g,h⟩
    · exact hl h
    exact h.same U
  intro y hy
  by_contra! hf
  obtain ⟨z,hz,hne⟩ := ha.2 y hy
  rcases hf z hz with h|⟨g,_,hyg,_⟩
  · exact hne h
  have hx : P.Large x := by
    unfold Large
    rw [← P.width_eq hyg,P.width_act]
    exact hy
  have hin (a : P.Block x) : P.r (D.ρ.act a.val g⁻¹) y := by
    simpa using P.invariant (P.r.trans a.property (P.r.symm hyg)) g⁻¹
  apply hu hx
  rw [Setoid.eq_top_iff]
  intro a b
  apply (transfer_trace hi hl he a b).mp
  let t := transfer hi hl he
  have ht := t.trans (hf _ (hin a)) (t.symm (hf _ (hin b)))
  simpa using transfer_invariant hi hl he ht g

namespace MaximalLevel

variable (h : P.MaximalLevel Q)
include h

theorem trace_max (hi : (P.internal x).Invariant U) (he : P.trace Q x ≤ U)
    (hu : P.Large x → U ≠ ⊤) : U ≤ P.trace Q x := by
  have hl := h.admissible.1
  have ht := h.maximal _ (transfer_invariant hi hl he)
    (transfer_admissible hi hl he h.admissible hu) (fun _ _ e => Or.inl e)
  intro y z hy
  exact ht ((transfer_trace hi hl he y z).mpr hy)

theorem small (hx : ¬ P.Large x) {y : X} (hy : P.r y x) : Q.r y x := by
  have ht : (P.internal x).Invariant ⊤ :=
    fun _ _ _ _ => Setoid.eq_top_iff.mp rfl _ _
  have he := h.trace_max ht le_top (fun e => False.elim (hx e))
  exact @he ⟨y,hy⟩ ⟨x,P.r.refl x⟩ (Setoid.eq_top_iff.mp rfl _ _)

theorem children (hx : P.Large x) :
    (P.internal x).MaximalPartition (P.trace Q x) := by
  refine ⟨P.trace_invariant Q x,?_,fun _ hi hne he => h.trace_max hi he (fun _ => hne)⟩
  intro htop
  obtain ⟨y,hy,hn⟩ := h.admissible.2 x hx
  exact hn (Setoid.eq_top_iff.mp htop ⟨y,hy⟩ ⟨x,P.r.refl x⟩)

theorem primitive (ho : P.InsideOrbits) (hx : P.Large x) :
    ((P.internal x).onBlocks _ (P.trace_invariant Q x)).Primitive :=
  (h.children hx).primitive (P.internal_transitive x ho)

end MaximalLevel
end GI.Service.Partition
