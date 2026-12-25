module

public import GIReduce.Abelian.Preliminary.Cover.Detect
public import GIReduce.Abelian.Preliminary.Cover.Direct
public import GIReduce.Abelian.Preliminary.Direct.Expanded

@[expose] public section

/-!
# Assembling the direct preliminary controller in a single chart

The detector, masked copies, and three saturated intersections all
use the original faithful chart. The denoted projections occur only
in the correctness proof, where each denominator is compared with
the prescribed kernel.
-/

namespace GI.Abelian.Preliminary.Cover

open GI.Faithful GI.Service GI.FiniteAlgebra.Transport Subgroup

variable {H : Type} [Group H] [DecidableEq H]
    {Q I : Type*} [Group Q] [DecidableEq I] (r : Request H) (θ : H →* Q)
    (M : Lifts θ r.left) (clip : (I → Bool) → H → H) (N L Z : List H)
    {n : ℕ} (V : Domain H (Fin n)) (rows : List I)

def input : GeneratorCoset H :=
  let b := classes r θ M clip N V
  ⟨Direct.generators r θ M rows (fun i => clip (b i)),1⟩

def linked : Linked H n :=
  ⟨V.ρ.toPerm,V.faithful,input r θ M clip N V rows,N,L,Z⟩

def script := (linked r θ M clip N L Z V rows).dialogue (firstCopy r) r.second

theorem input_length :
    (input r θ M clip N V rows).generators.length =
      r.first.length + rows.length * M.kernel.length :=
  Direct.generators_length _ _ _ _ _

variable {G : Type*} [Group G] {K : I → Type} [∀ i, Group (K i)] [Finite I]
    [∀ i, Finite (K i)] (q : H →* G) (π : G →* Q) (e : π.ker ≃* (∀ i, K i))
    (hθ : θ = π.comp q) (hc : Clips q π e clip)
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal] [(product π e E).Normal]
    (m : Moves π e) (h : ∀ i, Heavy.Accept (E i))
    (hq : Function.Surjective q) (hr : ∀ i, i ∈ rows)
    (hN : listGroup N = (joint π e E).ker.comap q)

include hθ hc hq hr hN

theorem input_exact :
    ((joint π e E).comp q) '' (input r θ M clip N V rows).solutions =
      ((joint π e E).comp q) '' (q ⁻¹' (Direct.expansion π e (r.left.map q) E m h : Set G)) := by
  let f := (joint π e E).comp q
  let b := classes r θ M clip N V
  have hf : Presents q f (joint π e E) := fun _ _ => Iff.rfl
  have hb : Direct.Identifies π e (r.left.map q) E b :=
    classes_exact r θ M clip N V q π e hθ hc E f hf hN
  rw [← GeneratorCoset.project_correct]
  have he : (input r θ M clip N V rows).project f =
      Direct.matchingInput r θ M rows (fun i => clip (b i)) f := by
    simp only [input,GeneratorCoset.project,Direct.matchingInput,map_one,b]
  rw [show ((joint π e E).comp q) = f from rfl,he]
  exact Direct.matching_exact q π e r θ M rows _ b f E m h
    (Direct.cuts π e q r θ M hθ clip hc b) hθ hb hf hq hr

variable [(product π e (Direct.centers E)).Normal] (uniform : ∀ i j, Nonempty (K i ≃* K j))
    (hn : r.Normalized q π e) (hL : listGroup L = (product π e E).comap q)
    (hZ : listGroup Z = (product π e (Direct.centers E)).comap q)
include m h uniform hn hL hZ

theorem script_spec :
    Spec r q (product π e (Direct.centers E)) (script r θ M clip N L Z V rows) := by
  let d := linked r θ M clip N L Z V rows
  let f := (joint π e E).comp q
  let g := (residualMap π e E).comp q
  let z := (residualMap π e (Direct.centers E)).comp q
  have hf : Presents q f (joint π e E) := fun _ _ => Iff.rfl
  have hg : Presents q g (residualMap π e E) := fun _ _ => Iff.rfl
  have hz : Presents q z (residualMap π e (Direct.centers E)) := fun _ _ => Iff.rfl
  have v : d.Valid (firstCopy r) r.second f g z := by
    refine ⟨hN,?_,?_,?_⟩
    · rw [(presents_iff q g _).mp hg,residualMap,QuotientGroup.ker_mk']
      exact hL
    · rw [(presents_iff q z _).mp hz,residualMap,QuotientGroup.ker_mk']
      exact hZ
    have he : f '' d.matched.solutions =
        f '' (q ⁻¹' (Direct.expansion π e (r.left.map q) E m h : Set G)) :=
      input_exact r θ M clip N V rows q π e hθ hc E m h hq hr hN
    rw [he]
    exact Direct.stages π e (r.left.map q) E m h q f g z hf hg hz _ _
      (firstCopy_image r q) hn.covers uniform
  refine ⟨fun s => (d.schedule _ _ s).1,fun s => (d.schedule _ _ s).2,?_⟩
  intro s hs
  change q '' answers ((d.dialogue (firstCopy r) r.second).run s) = _
  have resolve : Resolves q z (product π e (Direct.centers E)) := by
    intro x y
    rw [hz x y,quotient_agree,residualMap,QuotientGroup.ker_mk']
  rw [d.correct _ _ s f g z v q _ resolve hs,firstCopy_image]
  rfl

end GI.Abelian.Preliminary.Cover
