module

public import GIReduce.Bound.Height.Normalize.Check

@[expose] public section

/-!
# Pairing a common element and reversing the translation

The homogeneous map keeps exactly one action on both sides.
After multiplying by the chosen representative it parametrizes
the original coset bijectively.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

variable (C : x.Common) (ha : C.Inside A) (hb : C.Inside B)

def joinMap := ha.inclusion.prod hb.inclusion

theorem joinMap_read (g : C.group) :
    A.rightMap B (A.joinMap B C ha hb g) = g.val := rfl

theorem joinMap_left (g : C.group) :
    A.leftMap B (A.joinMap B C ha hb g) = g.val := rfl

theorem joinMap_injective : Function.Injective (A.joinMap B C ha hb) := by
  intro g h he
  exact Subtype.ext (congrArg (A.rightMap B) he)

variable (z : GeneratorCoset (A.Product B))

def place (g : C.group) := A.joinMap B C ha hb g * z.rep

theorem place_injective : Function.Injective (A.place B C ha hb z) :=
  fun _ _ he => A.joinMap_injective B C ha hb (mul_right_cancel he)

variable (u : Perm n) (hz : z.solutions ⊆ A.equality B u)

include hz in
theorem place_equality (g : C.group) : A.place B C ha hb z g ∈ A.equality B u :=
  A.equal_products B u _ _ (A.representative B z u hz) rfl

def put := A.place B (A.normalized B z) (A.common_left B z u hz) (A.common_right B z) z

theorem place_put (p : A.Product B) (hp : p ∈ listGroup z.generators) :
    A.put B z u hz ⟨A.rightMap B p,⟨p,hp,rfl⟩⟩ = p*z.rep := by
  unfold put place
  apply congrArg (fun v => v*z.rep)
  have he : p.2.val = p.1.val :=
    congrArg (fun g : x.P.hull => g.val) (A.homogeneous B z u hz p hp).symm
  exact Prod.ext (Subtype.ext he) rfl

theorem put_mem (g : (A.normalized B z).group) :
    A.put B z u hz g ∈ z.solutions := by
  obtain ⟨p,hp,he⟩ := g.property
  have hg : (⟨A.rightMap B p,⟨p,hp,rfl⟩⟩ : (A.normalized B z).group) = g := Subtype.ext he
  rw [← hg,A.place_put B z u hz p hp]
  exact (mul_mem_rightSet _ _ _).mpr hp

theorem put_onto {p : A.Product B} (hp : p ∈ z.solutions) :
    ∃ g, A.put B z u hz g = p :=
  ⟨⟨_,⟨p*z.rep⁻¹,hp,rfl⟩⟩,(A.place_put B z u hz (p*z.rep⁻¹) hp).trans
    (inv_mul_cancel_right _ _)⟩

theorem put_range : Set.range (A.put B z u hz) = z.solutions :=
  Set.ext fun _ => ⟨by rintro ⟨g,rfl⟩; exact A.put_mem B z u hz g,A.put_onto B z u hz⟩

end GI.Faithful.Linked.Presented.Side
