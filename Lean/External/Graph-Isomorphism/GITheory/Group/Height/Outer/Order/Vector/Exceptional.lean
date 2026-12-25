module

public import GITheory.Group.Height.Outer.Order.Vector.Scale
public import GITheory.Group.Height.Proper.Diagram
public import GITheory.Group.Height.Proper.Split

@[expose] public section

/-!
# A degree power for the exceptional automorphism groups

For the split models use the dedicated generation estimate. For the
diagram models retain the dimension of the twisted cover, including
the factor two which accounts for fields of fewer than four elements.
All these bounds are linear in the binary width of the original degree.
-/

namespace GI.Simple

universe u v

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T] {d b c : ℕ}

omit [Finite T] [IsSimpleGroup T] in
theorem DiagramExceptional.vector_root (h : DiagramExceptional.{u,v} T) :
    BoundedRoot.{u,0} T (2*12168) := by
  obtain ⟨I,M,N,_,_,_,P,_,a,D,p,_,m,e,hm,hb,K,hK,q,hq,hk⟩ := h
  have he : 0 < e := by rcases hb with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  exact D.standard_intermediate hm he hb.vertex.1 hb.vertex.2 hK q hq hk
    (Nat.mul_le_mul_left 2 hb.dimension_bound)

private theorem estimate (hd : EmbedsSym d T) (h : BoundedRoot.{u,v} T b)
    (ha : Nat.card (MulAut T) ≤ Nat.card T ^ c)
    (hc : 2*b*c ≤ 17408*Scales.vectorPadBits) :
    Nat.card (MulAut T) ≤ d^(17408*Scales.vectorPadBits) := by
  apply ha.trans
  apply (Nat.pow_le_pow_left (h.order hd) _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hd.two_le) hc

private theorem estimate_root (hd : EmbedsSym d T) (h : BoundedRoot.{u,v} T b)
    (hc : 2*b*(2+2*b) ≤ 17408*Scales.vectorPadBits) :
    Nat.card (MulAut T) ≤ d^(17408*Scales.vectorPadBits) :=
  estimate hd h h.aut_power hc

theorem ExceptionalModel.vector_order (h : ExceptionalModel T) (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ d^(17408*Scales.vectorPadBits) := by
  rcases h with h|h|h|h|h|h
  · exact estimate_root hd (BoundedRoot.of_small.{u,0} h) (by decide)
  · exact estimate_root hd h.bounded (by decide)
  · exact estimate_root hd h.bounded (by decide)
  · exact estimate_root hd h.bounded (by decide)
  · obtain ⟨xs,hg,hl⟩ := h.generators
    exact estimate hd h.bounded (aut_generators xs hg hl) (by decide)
  obtain ⟨xs,hg,hl⟩ := h.generators
  exact estimate hd h.vector_root (aut_generators xs hg hl) (by decide)

end GI.Simple
