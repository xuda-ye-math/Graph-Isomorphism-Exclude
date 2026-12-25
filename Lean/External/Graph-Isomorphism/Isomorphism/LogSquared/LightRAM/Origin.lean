module

public import Isomorphism.LogSquared.LightRAM.Issued
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Law

@[expose] public section

/-! # Retain the exact projective action in original coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.Position.Batches.Mixed GI.RAM.ShortRead

namespace Job

variable (r : Job)

abbrev Stage := Vector.State.{0} r.B.G r.B.P r.B.F r.A.W

abbrev Coordinates (z : r.Stage) := z.N.V →ₗ[r.B.F] (Fin r.dim → r.B.F)

abbrev reframe (z : r.Stage) (f : r.Coordinates z) : Job :=
  { r with z := z, frame := f }

abbrev tailAction := EqualizerRAM.back r.N.R.domain r.B.v

/-- A single root operator suffices on the image of every descendant.
The suffix permutation identifies its group argument exactly. -/
def Preserves (z : r.Stage) (f : r.Coordinates z) : Prop :=
  ∀ g : z.N.A.ambient, ∃ g₀ : r.N.A.ambient,
    r.tailAction g₀ = (r.reframe z f).tailAction g ∧
    ∀ y, ∃ y₀, r.frame y₀ = f y ∧
      r.frame (r.N.D.action.act g₀ y₀) = f (z.N.D.action.act g y)

def From (j : Job) := ∃ (z : r.Stage) (f : r.Coordinates z),
    j = r.reframe z f ∧ Function.Injective f ∧ r.Preserves z f

theorem from_self (h : Function.Injective r.frame) : r.From r :=
  ⟨r.z,r.frame,rfl,h,fun g => ⟨g,rfl,fun y => ⟨y,rfl,rfl⟩⟩⟩

theorem from_edge {j k : Job} (hj : r.From j) (hk : k ∈ j.children) : r.From k := by
  obtain ⟨z,f,rfl,hf,hz⟩ := hj
  let a := r.reframe z f
  obtain ⟨i,q,v,c,rfl,h⟩ := a.edge hk
  refine ⟨_,(a.below i q v c).frame,rfl,?_,?_⟩
  · intro x y e
    exact Subtype.ext (hf e)
  intro g
  obtain ⟨u,hu,he⟩ := hz (a.N.A.included (a.row i) g)
  refine ⟨u,hu.trans (EqualizerRAM.Child.suffix a.N.R a.B.v a.z.p i g).symm,?_⟩
  intro y
  obtain ⟨w,hw,hm⟩ := he y.val
  exact ⟨w,hw,hm.trans (congrArg f (a.action_val i q v c h g y).symm)⟩

theorem from_visit {mail : Job → Bits} {j : Job} (h : Function.Injective r.frame)
    (v : (machine mail).Visit r j) : r.From j := by
  induction v with
  | root => exact r.from_self h
  | @child a b _ step ih =>
    simp only [machine] at step
    exact @from_edge r a b ih step

end Job

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
