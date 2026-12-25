module

public import GIReduce.Bound.Ordinary.Canonical.Lift
public import GIReduce.Bound.Ordinary.Exact.Solver
public import GIReduce.Bound.Ordinary.Enlarge.Label

@[expose] public section

/-!
# Replacing all future lift lookups by a finite register

The replacement does not change the cover, generators, top, slots
or coordinate homomorphisms. The class of permitted external calls,
the ordinary cost parameters and the exact-top certificate transfer.
-/

namespace GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j : Internal d} (F : Frame j)

def install (R : F.Register) : Frame j := { F with
  lift := R.lift
  value := R.value
  same := R.same
  different := fun i a h k => R.different i k a h }

def normalized := F.install F.register

def Tabulated : Prop := ∃ R : F.Register, ∀ i k, F.lift i k = R.lift i k

namespace Register

variable {F} (R : F.Register)

def installed : (F.install R).Register := ⟨R.entries,R.generated,R.short⟩

theorem tabulated : (F.install R).Tabulated := ⟨R.installed,fun _ _ => rfl⟩

theorem exact_iff : (F.install R).Exact ↔ F.Exact := Iff.rfl

theorem allowed_iff (c : Rules) (z : Short d) :
    (F.install R).Allowed c z ↔ F.Allowed c z :=
  ⟨fun h => ⟨h.bits,h.top,h.degree,h.index⟩,fun h => ⟨h.bits,h.top,h.degree,h.index⟩⟩

def rename (c : Rules) (z : (F.install R).Request c) : F.Request c :=
  ⟨z.val,(R.allowed_iff _ _).mp z.property⟩

def requests (c : Rules) : (F.install R).Request c ≃ F.Request c where
  toFun := R.rename c
  invFun z := ⟨z.val,(R.allowed_iff _ _).mpr z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Register

theorem normalized_tabulated : F.normalized.Tabulated := F.register.tabulated

theorem normalized_exact : F.normalized.Exact ↔ F.Exact := Iff.rfl

theorem normalized_scale : F.normalized.scale = F.scale := rfl

theorem normalized_mass : F.normalized.taskMass = F.taskMass := rfl

theorem normalized_potential : F.normalized.taskPotential = F.taskPotential := by
  have hs : F.normalized.score = F.score := funext fun i => by cases i <;> rfl
  exact congrArg (fun s : Option (Fin F.m) → ℝ => Finset.univ.sup' Finset.univ_nonempty s) hs

theorem normalized_label : F.normalized.taskLabel = F.taskLabel := by
  rw [taskLabel,taskLabel,F.normalized_potential]

end GI.Faithful.Ordinary.Frame
