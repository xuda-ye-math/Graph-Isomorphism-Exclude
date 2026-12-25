module

public import GITheory.Group.Blocks.Refine

@[expose] public section

/-!
# Stabilizers on blocks and transport of subpartitions

A partition invariant under a block stabilizer can be transferred
to all translates of the block. Agreement of two transporters on
the target block makes the resulting relation well defined.
-/

namespace GI.Service.Partition

variable {G X : Type*} [Group G] {D : Domain G X}
    (P Q : Partition D) (x : X)

/-- The pointwise orbit restriction used throughout the forest. -/
def InsideOrbits : Prop := P.r ≤ D.ρ.orbitPartition ⊤

def fixer := P.action.stabilizer (Quotient.mk P.r x)

theorem mem_fixer (g : G) : g ∈ P.fixer x ↔ P.r (D.ρ.act x g) x :=
  ⟨Quotient.exact,Quotient.sound⟩

theorem fixes_of_move {y : X} (hy : P.r y x) {g : G} (hg : P.r (D.ρ.act y g) x) :
    g ∈ P.fixer x :=
  (P.mem_fixer x g).mpr (P.r.trans (P.invariant (P.r.symm hy) g) hg)

def internal : RightAction (P.fixer x) (P.Block x) where
  act y g := ⟨D.ρ.act y.val g.val,
    P.r.trans (P.invariant y.property g.val) ((P.mem_fixer x g.val).mp g.property)⟩
  act_one y := Subtype.ext (D.ρ.act_one y.val)
  act_mul y g h := Subtype.ext (D.ρ.act_mul y.val g.val h.val)

theorem internal_transitive (h : P.InsideOrbits) : (P.internal x).Transitive := by
  intro y z
  obtain ⟨g,_,hg⟩ := h (P.r.trans y.property (P.r.symm z.property))
  exact ⟨⟨g,P.fixes_of_move x y.property (hg.symm ▸ z.property)⟩,Subtype.ext hg⟩

def trace : Setoid (P.Block x) := Setoid.comap Subtype.val Q.r

theorem trace_invariant : (P.internal x).Invariant (P.trace Q x) :=
  fun _ _ h g => Q.invariant h g.val

variable {P Q x} (U : Setoid (P.Block x))

def Compare (y z : X) (g : G) : Prop :=
  ∃ hy : P.r (D.ρ.act y g) x, ∃ hz : P.r (D.ρ.act z g) x,
    U ⟨_,hy⟩ ⟨_,hz⟩

theorem Compare.same {y z : X} {g : G} (h : Compare U y z g) : P.r y z := by
  obtain ⟨hy,hz,_⟩ := h
  simpa using P.invariant (P.r.trans hy (P.r.symm hz)) g⁻¹

variable {U} (hi : (P.internal x).Invariant U)

include hi in
theorem Compare.move {y z : X} {g a : G} (h : Compare U y z g)
    (hy : P.r (D.ρ.act y a) x) : Compare U y z a := by
  obtain ⟨hy',hz',h⟩ := h
  have hf : g⁻¹ * a ∈ P.fixer x := P.fixes_of_move x hy' (by rw [D.ρ.act_mul,D.ρ.act_inv];exact hy)
  have hz : P.r (D.ρ.act z a) x := P.r.trans (P.invariant
    (Compare.same U (g := g) (y := z) (z := y) ⟨hz',hy',U.symm h⟩) a) hy
  have e := hi h ⟨_,hf⟩
  have h1 : (P.internal x).act ⟨_,hy'⟩ ⟨_,hf⟩ = ⟨_,hy⟩ :=
    Subtype.ext (by change D.ρ.act _ (g⁻¹*a) = _; rw [D.ρ.act_mul,D.ρ.act_inv])
  have h2 : (P.internal x).act ⟨_,hz'⟩ ⟨_,hf⟩ = ⟨_,hz⟩ :=
    Subtype.ext (by change D.ρ.act _ (g⁻¹*a) = _; rw [D.ρ.act_mul,D.ρ.act_inv])
  exact ⟨hy,hz,h1 ▸ h2 ▸ e⟩

def Joined (Q : Partition D) (U : Setoid (P.Block x)) (y z : X) : Prop :=
  Q.r y z ∨ ∃ g, Compare U y z g

theorem Joined.symm {y z : X} (h : Joined Q U y z) : Joined Q U z y := by
  rcases h with h|⟨g,hy,hz,h⟩
  · exact .inl (Q.r.symm h)
  exact .inr ⟨g,hz,hy,U.symm h⟩

variable (hl : Q.r ≤ P.r) (he : P.trace Q x ≤ U)

include hi hl he in
theorem Joined.move {y z : X} {g : G} (h : Joined Q U y z)
    (hy : P.r (D.ρ.act y g) x) : Compare U y z g := by
  rcases h with h|⟨_,h⟩
  · have hq := Q.invariant h g
    exact ⟨hy,P.r.trans (P.r.symm (hl hq)) hy,he hq⟩
  exact h.move hi hy

include hi hl he in
def transfer : Setoid X where
  r := Joined Q U
  iseqv := {
    refl := fun _ => .inl (Q.r.refl _)
    symm := Joined.symm
    trans := by
      intro y z w hy hz
      rcases hy with hy|⟨g,hy,hz',h⟩
      · rcases hz with hz|⟨g,hz,hw,h⟩
        · exact .inl (Q.r.trans hy hz)
        obtain ⟨_,hy',h'⟩ := Joined.move hi hl he (.inl (Q.r.symm hy)) hz
        exact .inr ⟨g,hy',hw,U.trans (U.symm h') h⟩
      obtain ⟨_,hw,h'⟩ := Joined.move hi hl he hz hz'
      exact .inr ⟨g,hy,hw,U.trans h h'⟩ }

end GI.Service.Partition
