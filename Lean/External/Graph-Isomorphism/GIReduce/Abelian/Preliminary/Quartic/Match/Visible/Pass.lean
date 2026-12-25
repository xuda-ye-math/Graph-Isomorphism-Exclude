module

public import GIReduce.Abelian.Heavy.Central.Symbols

@[expose] public section

/-!
# Moving marked symbols between different boards

An isomorphism of the accepted preimages that identifies the two
denominators transports the computed simple projections. Its action
on marks is determined by the kernels and inverse images of symbols.
No compatible choice of simple quotient or alphabet is required.
-/

namespace GI.Abelian.Heavy.Compute.Central.Board

open GI.Height.Compute GI.Faithful.Rows

variable {G X : Type} [Group G] [Fintype X]

structure Pass (F D : Board G X) where
  map : F.W ≃* D.W
  respects : ∀ w : F.W, (map w).val ∈ D.A ↔ w.val ∈ F.A

namespace Pass

variable {F D H : Board G X} (u : Pass F D)

def carry : Carry ((QuotientGroup.mk' F.A).comp F.W.subtype)
    ((QuotientGroup.mk' D.A).comp D.W.subtype) where
  map := u.map
  respects w := by
    rw [← MonoidHom.mem_ker, ← MonoidHom.mem_ker, D.kernel_iff, F.kernel_iff]
    exact u.respects w

def symm : Pass D F where
  map := u.map.symm
  respects w := (u.respects (u.map.symm w)).symm.trans (by rw [u.map.apply_symm_apply])

variable [DecidableEq X] [DecidableEq G]

def transport := F.factors.transport D.factors u.carry
  (F.domain.restrict F.W) F.gens F.generated (D.domain.restrict D.W) D.gens D.generated

def move (i : F.Index) : D.Index := u.transport.slots i

def iso (i : F.Index) : F.Atom i ≃* D.Atom (u.move i) := u.transport.value i

theorem iso_proj (i : F.Index) (w : F.W) :
    u.iso i (F.proj i w) = D.proj (u.move i) (u.map w) :=
  u.transport.exact i w

theorem move_kernel (i : F.Index) (w : F.W) :
    D.proj (u.move i) (u.map w) = 1 ↔ F.proj i w = 1 := by
  rw [← u.iso_proj, map_eq_one_iff _ (u.iso i).injective]

def shift (p : F.Mark) : D.Mark :=
  ⟨u.move p.1, (F.alphabet p.1).transport _ (u.iso p.1) p.2⟩

theorem signal_shift (p : F.Mark) (w : F.W) :
    u.map w ∈ D.signal (u.shift p) ↔ w ∈ F.signal p := by
  change D.proj (u.move p.1) (u.map w) ∈
    (D.alphabet (u.move p.1)).points.get ((F.alphabet p.1).transport _ (u.iso p.1) p.2) ↔ _
  rw [← u.iso_proj, Alphabet.transported]
  exact Finset.mem_map' (u.iso p.1).toEquiv.toEmbedding

theorem shift_comp (v : Pass D H) (r : Pass F H)
    (h : ∀ w, r.map w = v.map (u.map w)) (p : F.Mark) :
    r.shift p = v.shift (u.shift p) := by
  apply H.mark_eq
  · apply H.factors.injective
    apply Subgroup.ext
    intro x
    obtain ⟨w, rfl⟩ := r.map.surjective x
    change H.proj (r.move p.1) _ = 1 ↔ H.proj (v.move (u.move p.1)) _ = 1
    rw [r.move_kernel, h, v.move_kernel, u.move_kernel]
  ext x
  obtain ⟨w, rfl⟩ := r.map.surjective x
  rw [r.signal_shift, h, v.signal_shift, u.signal_shift]

theorem shift_cancel (v : Pass D F)
    (h : ∀ w, v.map (u.map w) = w) (p : F.Mark) :
    v.shift (u.shift p) = p := by
  apply F.mark_eq
  · apply F.factors.injective
    apply Subgroup.ext
    intro w
    change F.proj (v.move (u.move p.1)) w = 1 ↔ F.proj p.1 w = 1
    simpa only [h w] using ((v.move_kernel (u.move p.1) (u.map w)).trans (u.move_kernel p.1 w))
  ext w
  simpa only [h w] using ((v.signal_shift (u.shift p) (u.map w)).trans (u.signal_shift p w))

def equiv : F.Mark ≃ D.Mark where
  toFun := u.shift
  invFun := u.symm.shift
  left_inv := u.shift_cancel u.symm u.map.symm_apply_apply
  right_inv := u.symm.shift_cancel u u.map.apply_symm_apply

theorem shift_inner (r : Pass F F) (g : G)
    (h : ∀ w, r.map w = MulAut.conjNormal g w) (p : F.Mark) :
    r.shift p = F.marked g p := by
  apply F.mark_eq
  · apply F.factors.injective
    apply Subgroup.ext
    intro x
    obtain ⟨w, rfl⟩ := r.map.surjective x
    change F.proj (r.move p.1) _ = 1 ↔ F.proj (F.move g p.1) _ = 1
    rw [r.move_kernel, h, F.move_kernel]
  ext x
  obtain ⟨w, rfl⟩ := r.map.surjective x
  change _ ↔ _ ∈ F.signal (F.shift g p)
  rw [r.signal_shift, h, F.signal_shift]

end Pass
end GI.Abelian.Heavy.Compute.Central.Board

