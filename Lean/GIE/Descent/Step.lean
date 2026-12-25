module

public import GIE.Descent.Packets
public import GIE.Hypergraph.Edges

@[expose] public section

/-! # Exact refinement in the original point group -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv
open GIE.Records (Weighted)

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

structure Step where
  b : ℕ
  gens : List (Map b)
  s : Stamp (listGroup gens)
  X : List (Row b)
  Y : List (Row b)
  z : GeneratorCoset (Map b)
  left : Live X
  right : Live Y
  parent : z.solutions = {g | Carries (listGroup gens) X Y g}

namespace Step

variable (q : Step)

theorem witness : Carries (listGroup q.gens) q.X q.Y q.z.rep := by
  change q.z.rep ∈ {g | Carries (listGroup q.gens) q.X q.Y g}
  rw [← q.parent,GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel]
  exact Subgroup.one_mem _

theorem stable : Base (listGroup q.gens) q.X (listGroup q.z.generators) := by
  refine ⟨q.left,fun a => ?_⟩
  have e : a.val*q.z.rep ∈ q.z.solutions := by
    rw [GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel_right]
    exact a.property
  rw [q.parent,Set.mem_ofPred_eq] at e
  simpa only [mul_inv_cancel_right] using e.mul q.witness.symm

def request : Tuples.Request :=
  ⟨q.b,max 5 q.b,(q.X.length+1)*q.s.u,q.X.length+1,q.s.k,listGroup q.z.generators,
    (Hypergraph.symmetric q.b).restrict q.z.generators,letters q.s q.stable,marker q.stable,
    q.X.map (q.s.packet q.X 1),q.Y.map (q.s.packet q.X q.z.rep⁻¹)⟩

def call : Tuples.Request.Coset := ⟨q.request,q.z.rep,1,1⟩

theorem correct : q.call.solutions = {g | Carries q.s.fixes q.X q.Y g} := by
  let P := listGroup q.z.generators
  have e (x : P) :
      GIE.Records.Weighted.carries (Tuples.contents q.request.X) (Tuples.contents q.request.Y)
        (Tuples.action (q.request.μ x * 1) (q.request.ρ x * 1)) ↔
      Carries q.s.fixes q.X q.Y (x.val*q.z.rep) := by
    rw [mul_one,mul_one]
    exact q.s.step q.stable x q.right q.witness
  apply Set.ext
  intro (g : Map q.b)
  constructor
  · rintro ⟨x,h,rfl⟩
    exact (e x).mp h
  · intro h
    change Carries q.s.fixes q.X q.Y g at h
    have v := h.up q.s.le
    have m : g ∈ q.z.solutions := q.parent.symm ▸ (show g ∈ {i |
      Carries (listGroup q.gens) q.X q.Y i} from v)
    let x : P := ⟨g*q.z.rep⁻¹,m⟩
    have a : x.val*q.z.rep = g := inv_mul_cancel_right _ _
    exact ⟨x,(e x).mpr (a.symm ▸ h),a⟩

def solve (S : CoprimeSolver) : Fiber {g | Carries q.s.fixes q.X q.Y g} (q.b*q.b) :=
  (q.call.solve S).ofEq q.correct

end Step

def unitRow (b : ℕ) : Row b := ⟨[],[],1,1⟩

theorem single (R : Subgroup (Map b)) (f : Map b) :
    Carries R [unitRow b] [unitRow b] f ↔ f ∈ R := by
  have e : name R f (unitRow b) = name R 1 (unitRow b) ↔ f ∈ R := by
    simp [related,unitRow]
  constructor
  · intro h
    obtain ⟨y,m,u⟩ := support ((h (name R f (unitRow b))) ▸
      contribute (X := [unitRow b]) (F := name R f) (x := unitRow b) (by simp) (by simp [unitRow]))
    rw [List.mem_singleton.mp m] at u
    exact e.mp u.symm
  · intro h q
    simp only [total,List.map_cons,List.map_nil,e.mpr h]
    by_cases v : name R 1 (unitRow b) = q <;> simp [v]

def stabilizer (l : List (Map b)) (s : Stamp (listGroup l)) : Step where
  b := b
  gens := l
  s := s
  X := [unitRow b]
  Y := [unitRow b]
  z := ⟨l,1⟩
  left := by simp [Live,unitRow]
  right := by simp [Live,unitRow]
  parent := by ext g; simp [GeneratorCoset.solutions,mem_rightSet,single]

theorem stabilizer_eq (l : List (Map b)) (s : Stamp (listGroup l)) :
    (stabilizer l s).call.solutions = (s.fixes : Set (Map b)) := by
  rw [Step.correct]
  exact Set.ext fun g => single s.fixes g

end GIE.Descent
