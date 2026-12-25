module

public import GIReduce.Bound.Height.Equations.Resolve

@[expose] public section

/-!
# Resolving elementary questions in either frame

The residual equation is forwarded unchanged in the active case.
An equation through the top is resolved locally and contributes no
active visit. Both branches are charged in the original measure.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Resolution

open GI.Bound GI.Faithful.Ordinary.Elementary

variable {d k : ℕ} {j i : Internal d} {F : Frame j} {R : Frame i}
    {C q : Rules} {ht : F.Exact} {hd : 5 ≤ d} {u v : Monomial}
    (g : ∀ p : F.Open ht hd k, R.ShortProgram C p.Reply)

def direct (T : F.EquationTop hd k q u v) (B : R.Bridge F C q)
    (x : Call F hd k) :
    Resolve (u.substitute copySize) (v.substitute copySize) g (.affine x) where
  body := (T.split B (fun e => g (.active e)) x).body
  visits f := ((T.split B (fun e => g (.active e)) x).visits f).map Open.active
  valid f _ hf hr := by
    apply T.split_valid B (fun e => g (.active e)) x f hf
    intro e he
    exact hr (.active e) (List.mem_map.mpr ⟨e,he,rfl⟩)
  inside f hx p hp := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact T.split_inside B (fun e => g (.active e)) x f hx e he
  work f := by
    rw [List.map_map]
    exact (T.split_scope B (fun e => g (.active e)) x f F.selfScope).1
  calls f := by
    rw [List.map_map]
    exact (T.split_scope B (fun e => g (.active e)) x f F.selfScope).2
  charge f := by simp [Function.comp_def,Open.allowance,Pending.allowance]
  equations f := by
    rw [List.map_map]
    exact T.split_mass B (fun e => g (.active e)) x f
  length f := by
    rw [List.length_map]
    exact T.split_count B (fun e => g (.active e)) x f

def copy (z : GeneratorCoset F.Fiber)
    (T : (F.originalFrame z).EquationTop hd k q u v)
    (B : R.Bridge (F.originalFrame z) C q)
    (x : Call (F.originalFrame z) hd k) :
    Resolve (u.substitute copySize) (v.substitute copySize) g (.affineCopy z x) where
  body := (T.split B (fun e => g (.activeCopy z e)) x).body
  visits f := ((T.split B (fun e => g (.activeCopy z e)) x).visits f).map (Open.activeCopy z)
  valid f _ hf hr := by
    apply T.split_valid B (fun e => g (.activeCopy z e)) x f hf
    intro e he
    exact hr (.activeCopy z e) (List.mem_map.mpr ⟨e,he,rfl⟩)
  inside f hx p hp := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact T.split_inside B (fun e => g (.activeCopy z e)) x f hx e he
  work f := by
    rw [List.map_map]
    exact (T.split_scope B (fun e => g (.activeCopy z e)) x f (F.copyScope z)).1
  calls f := by
    rw [List.map_map]
    exact (T.split_scope B (fun e => g (.activeCopy z e)) x f (F.copyScope z)).2
  charge f := by simp [Function.comp_def,Open.allowance,Pending.allowance]
  equations f := by
    rw [List.map_map]
    exact T.split_mass B (fun e => g (.activeCopy z e)) x f
  length f := by
    rw [List.length_map]
    exact T.split_count B (fun e => g (.activeCopy z e)) x f

end GI.Faithful.Ordinary.Frame.Resolution
