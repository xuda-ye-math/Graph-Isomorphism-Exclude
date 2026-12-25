module

public import GIReduce.LogSquared.Tables.Layer

@[expose] public section

/-!
# Reading a common base after intersection in the visible quotient

Independent kernel twists must be removed before taking the first
coordinate. The decoder retains all coordinate choices on generators.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (p : Layer ρ σ) (a : Fin m)
    (c : Cells G n) (u : G) (l : List (σ.stabilizer a))
variable (hl : Image.Covers (p.children a).action l)
    (z : (p.grid a c u).Assignment) (hz : z ∈ allowed (p.grid a c u) (tops p a l))
    (hc : Rectangle (entries c)) (hf : μ.ker ≤ ρ.toPerm.ker) (hv : Row.Rows μ.ker c)

include hl hz hc hf hv in
theorem rigid : Diagonal.Rigid μ (left z (tops p a l)) (p.right R a u) := by
  constructor
  · intro x y hx hy
    have h := left_iff z _ _ (p.rectangle a hc u) (covers p a c u l hl) hz
    obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hy
    obtain ⟨hm,hw⟩ := (h x).mp hx
    apply (h _).mpr
    rw [Wreath.mul_outer,ho,one_mul]
    refine ⟨fun i => ?_,hw⟩
    rw [Wreath.mul_base,ho,inv_one,Equiv.Perm.one_apply]
    exact hv _ _ (hm i) (hb i)
  · rw [p.right_exact]
    exact p.track_shared _ _
  rw [p.right_exact]
  rintro g hg _ ⟨v,rfl⟩
  let t : σ.stabilizer a := ⟨g,(σ.ker_iff_fixed _).mp (Row.parent_fixed p hf hg) a⟩
  have he : p.copy a t = (⟨fun _ => g,1⟩ : p.Local a) :=
    Wreath.ext rfl (MonoidHom.mem_ker.mp (Row.child_fixed p a hf (show t ∈
      μ.ker.comap (σ.stabilizer a).subtype from hg)))
  exact ⟨t*v,by rw [map_mul,he,mul_assoc]⟩

def decode (b : Answer (p.Local a)) : Answer G :=
  let i : (p.children a).Index := ⟨0,p.positive a⟩
  shrink R ((b.map (Diagonal.recover i)).map (Shared.project i))

include hl hz hc hf hv in
theorem decode_exact (b : Answer (p.Local a))
    (h : let π := Wreath.map (p.children a).Index μ
         (GeneratorCoset.interpret b).solutions = π ⁻¹'
          (((left z (tops p a l)).project π).solutions ∩ ((p.right R a u).project π).solutions)) :
    Exact (decode R p a b) (p.table (entries c) a (σ.act a u)) := by
  let i : (p.children a).Index := ⟨0,p.positive a⟩
  have he := (rigid R p a c u l hl z hz hc hf hv).recover_exact i b h
  rw [operands R p a c u l hl z hz hc] at he
  have hs : (GeneratorCoset.interpret (b.map (Diagonal.recover i))).solutions ⊆
      (shared G (p.children a).Index : Set (p.Local a)) := by
    rw [he]
    exact Set.inter_subset_right.trans (p.track_shared a u)
  exact (shrink_exact R _).trans ((Shared.answer_exact i _ hs).trans
    ((congrArg (Set.image (Shared.read i)) he).trans (p.block_image a _ u i)))

end GI.LogSquared.Star
