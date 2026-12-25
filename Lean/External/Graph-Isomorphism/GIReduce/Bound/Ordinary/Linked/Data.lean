module

public import GIReduce.Bound.Ordinary.Linked.Validate
public import GITheory.Bound.Linked.Return
public import GITheory.Group.Sift.Transport

@[expose] public section

/-!
# Numbered data of a matching problem with independent fibers

The cover acts faithfully on its own domain. The actions on
points and rows may both have kernels. A Boolean incidence matrix
specifies the active fibers, with no surjectivity assumption.
-/

namespace GI.Faithful.Linked

structure Input (d m s k n : ℕ) (G Q : Type) [Group G] [Group Q] where
  system : System G Q (Fin k) (Fin n)
  source : Fin n → Bool
  target : Fin n → Bool
  cover : G →* Perm m
  faithful : Function.Injective cover
  generators : List G
  generated : listGroup generators = ⊤
  numbered : Numbered d s Q
  onto : Function.Surjective system.top
  incidence : Fin k → Fin n → Bool
  incidence_eq : ∀ i x, incidence i x = true ↔ x ∈ system.fiber i

namespace Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)

abbrev S := t.system

abbrev cell := t.S.entry t.source t.target

abbrev matrix := t.S.matrix t.source t.target

abbrev solutions := t.S.solutions t.source t.target

abbrev Rows := Fin k → Fin k → Answer G

def points (i : Fin k) := (List.finRange n).filter (t.incidence i)

def region (p : Fin k → Bool) :=
  (List.finRange n).filter fun x => (List.finRange k).any fun i => p i && t.incidence i x

abbrev other (i : Fin k) := t.region fun j => decide (j ≠ i)

abbrev active := t.region fun _ => true

theorem mem_points (i : Fin k) (x : Fin n) : x ∈ t.points i ↔ x ∈ t.S.fiber i := by
  simp [points,t.incidence_eq]

theorem mem_other (i : Fin k) (x : Fin n) : x ∈ t.other i ↔ x ∈ t.S.outside i := by
  simp [other,region,t.incidence_eq,System.outside]

theorem mem_active (x : Fin n) : x ∈ t.active ↔ x ∈ t.S.active := by
  simp [active,region,t.incidence_eq,System.active]

theorem region_length (p : Fin k → Bool) : (t.region p).length ≤ n :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

theorem points_length (i : Fin k) : (t.points i).length ≤ n :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

def lift (l : List G) : Lifts t.S.top (listGroup l) :=
  Lifts.compute t.cover t.numbered.action t.faithful t.numbered.injective t.S.top l

theorem lift_size (l : List G) :
    (t.lift l).kernel.length ≤ l.length + (s+m)*(m+s) :=
  Lifts.kernelList_length _ _ t.faithful _ _

def pick := (t.lift t.generators).pick

theorem pick_top (q : Q) : t.S.top (t.pick q) = q := by
  apply (t.lift _).maps
  rw [t.generated,Subgroup.map_top_of_surjective _ t.onto]
  exact Subgroup.mem_top _

theorem kernel_eq : listGroup (t.lift t.generators).kernel = t.S.top.ker := by
  rw [(t.lift _).kernel_eq,t.generated,top_inf_eq]

end Input
end GI.Faithful.Linked
