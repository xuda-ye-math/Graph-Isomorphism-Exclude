module

public import GITheory.Position.Disjoint

@[expose] public section

/-!
# The stabilizer in two commuting subgroups

Use the preimage in a direct product. No decomposition of an ambient
element needs to be computed, and the action may have a kernel.
-/

noncomputable section
namespace GI.Position

variable {S Z : Type*} [Group S] (K L : Subgroup S)
    (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l)

def joinMap (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l) : K × L →* S where
  toFun a := a.1.val * a.2.val
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
    rw [mul_assoc, ← mul_assoc b.1.val, (hc _ b.1.property _ a.2.property).eq]
    simp only [mul_assoc]

namespace Joint

variable (ρ : RightAction S Z) (z : Z)

def group (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l) := (ρ.stabilizer z).comap (joinMap K L hc)

def left (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l) : group K L ρ z hc →* K :=
  (MonoidHom.fst K L).comp (group K L ρ z hc).subtype

def right (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l) : group K L ρ z hc →* L :=
  (MonoidHom.snd K L).comp (group K L ρ z hc).subtype

theorem witness (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l)
    (k : K) (l : L) (h : ρ.act z k.val = ρ.act z l.val) :
    ∃ a : group K L ρ z hc, left K L ρ z hc a = k ∧ right K L ρ z hc a = l⁻¹ := by
  have he : (k,l⁻¹) ∈ group K L ρ z hc := by
    change ρ.act z (k.val * l.val⁻¹) = z
    rw [ρ.act_mul, h, ρ.act_inv]
  exact ⟨⟨_,he⟩,rfl,rfl⟩

theorem onto (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l)
    (h : ∀ k ∈ K, ∃ l ∈ L, ρ.act z k = ρ.act z l) :
    Function.Surjective (left K L ρ z hc) := by
  intro k
  obtain ⟨l,hl,he⟩ := h k.val k.property
  obtain ⟨a,ha,_⟩ := witness K L ρ z hc k ⟨l,hl⟩ he
  exact ⟨a,ha⟩

theorem fixed (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l)
    (h : (right K L ρ z hc).ker.map (left K L ρ z hc) = ⊤) : K ≤ ρ.stabilizer z := by
  intro x hx
  obtain ⟨a,ha,he⟩ := (show (⟨x,hx⟩ : K) ∈ (right K L ρ z hc).ker.map (left K L ρ z hc)
    from h.symm ▸ Subgroup.mem_top _)
  have hb : a.val.2.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
  have hl : a.val.1.val = x := congrArg Subtype.val he
  have hm : a.val.1.val * a.val.2.val ∈ ρ.stabilizer z := a.property
  rwa [hl,hb,mul_one] at hm

end Joint
end GI.Position
