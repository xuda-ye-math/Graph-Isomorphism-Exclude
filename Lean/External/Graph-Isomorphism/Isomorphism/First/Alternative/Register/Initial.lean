module

public import Isomorphism.First.Alternative.Register.Bounds

@[expose] public section

/-!
# Exact lookup and construction for pointwise frames

The owner map is invariant under the kernel. Restricting a kernel
permutation to one owner is therefore multiplicative. The actual
paired sifter returns the same element, even when the cover has a
denominator. The program can implement a single lookup directly
without reconstructing the paired transversal.
-/

namespace GI.RAM.FrameTable

open GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem invariant (g : F.kernel) (z : Fin j.degree) :
    F.owner (g.val.val z) = F.owner z := by
  rw [F.equivariant, show F.slots g.val = 1 from F.trivial g.property]
  rfl

def restrict (h : Pointwise F) (a : Fin F.m) : F.kernel →* F.kernel where
  toFun := F.lift a
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro z
    rw [h a 1 z]
    split <;> rfl
  map_mul' g k := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro z
    change (F.lift a (g*k)).val.val z = (F.lift a g).val.val ((F.lift a k).val.val z)
    rw [h a _ z,h a g _,h a k z]
    split <;> simp_all only [invariant, ↓reduceIte]
    rfl

theorem exact_lift (h : Pointwise F) (a : Fin F.m) (g : F.kernel) :
    F.register.lift a g = F.lift a g :=
  F.register_lift_eq_of_hom a (restrict F h a) (fun _ => rfl) g

theorem exact_install (h : Pointwise F) : F.normalized = F :=
  F.install_eq_of_lift _ (exact_lift F h)

theorem lift_run (h : Pointwise F) (a : Fin F.m) (g : F.kernel) (w : Bits)
    {N : ℕ} (s : State) (hs : Room F.owner a N s) (hw : (s.reg 0).length ≤ N)
    (hi : s.reg 0 = (Codec.permutation j.degree).put g.val.val ++ w) :
    RunsTo (emit clipped) s
      (s.set 1 ((Codec.permutation j.degree).put (F.register.installed.lift a g).val.val))
      (200*N^2) := by
  have he := clipped_entry F.owner a s hs.owner hs.key hs.hs hs.domain hs.slots hs.width hw
    _ _ (h a g) w hi
  have hm := emit_run he hs.domain s (Outside.refl s) hs.count hs.h₂ hs.h₃ hs.h₄
  rw [hs.h₁,List.append_nil,← exact_lift F h a g] at hm
  exact hm

def installedVector := vector fun a =>
  (F.register.installed.entries a).map fun z => (z.1.val.val,z.2.val.val)

theorem build (h : Pointwise F) : F.normalized = F ∧
    (∀ a g, F.register.installed.lift a g = F.lift a g) ∧
    RunsIn program (request F) (installedVector F) (j.measure^23) :=
  ⟨exact_install F h, exact_lift F h, run_external F h⟩

theorem whole_register (j : Internal d) : (whole j).normalized = whole j ∧
    (∀ a g, (whole j).register.installed.lift a g = g) ∧
    RunsIn program (request (whole j)) (installedVector (whole j)) (j.measure^23) :=
  build _ (whole_pointwise j)

theorem terminal_register {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p) :
    t.frame.normalized = t.frame ∧
    (∀ a g, t.frame.register.installed.lift a g = t.isolateLift a g) ∧
    RunsIn program (request t.frame) (installedVector t.frame) (t.promote.measure^23) :=
  build _ (terminal_pointwise t)

end GI.RAM.FrameTable
