module

public import GIReduce.Abelian.Preliminary.Cover.Restriction
public import GIReduce.Abelian.Preliminary.Direct.Read

@[expose] public section

/-!
# Detecting classes in the original chart

Each coordinate has a restricted kernel generated on the top kernel
of the chart. Mutual inclusion is tested by two sifts. The projection
and the denotation enter only the proof of the test.
-/

namespace GI.Abelian.Preliminary.Cover

open GI.Faithful GI.Service Subgroup

variable {D : Type} [Group D] [DecidableEq D] {n : ℕ} (U : Domain D (Fin n))

def contained (s t : List D) := s.all (U.member t)

theorem contained_iff (s t : List D) :
    contained U s t = true ↔ listGroup s ≤ listGroup t := by
  rw [contained,List.all_eq_true]
  unfold listGroup
  rw [Subgroup.closure_le]
  exact forall_congr' fun x => forall_congr' fun _ => U.member_iff _ _

def same (s t : List D) := contained U s t && contained U t s

theorem same_iff (s t : List D) :
    same U s t = true ↔ listGroup t = listGroup s := by
  rw [same,Bool.and_eq_true,contained_iff,contained_iff,and_comm,le_antisymm_iff]

variable {H : Type} [Group H] [DecidableEq H]
    {Q I : Type*} [Group Q] [DecidableEq I] (r : Request H) (θ : H →* Q)
    (M : Lifts θ r.left) (clip : (I → Bool) → H → H) (N : List H)
    (V : Domain H (Fin n))

def rowKernel (i : I) : List θ.ker :=
  restriction (Direct.kernelInput θ r M) N (fun x => clip (Direct.singleton i) x.val)
    (V.restrict θ.ker).ρ.toPerm V.ρ.toPerm

def classes (i j : I) : Bool :=
  same (V.restrict θ.ker) (rowKernel r θ M clip N V i) (rowKernel r θ M clip N V j)

omit [DecidableEq H] in
theorem row_length (i : I) :
    (rowKernel r θ M clip N V i).length ≤
      M.kernel.length + N.length + (n+(n+n))*((n+n)+n) := by
  apply (restriction_length _ _ _ _ _ (V.restrict θ.ker).faithful V.faithful).trans
  rw [Direct.kernelInput,liftList_length]

variable {G P : Type*} [Group G] [Group P] {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (π : G →* Q) (e : π.ker ≃* (∀ i, K i))
    (hθ : θ = π.comp q) (hc : Clips q π e clip)
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal] [(product π e E).Normal]
    (f : H →* P) (hf : Presents q f (joint π e E)) (hN : listGroup N = f.ker)
include hθ hc hf hN

theorem classes_exact :
    Direct.Identifies π e (r.left.map q) E (classes r θ M clip N V) := by
  let s := Direct.kernelInput θ r M
  let u := Direct.toKernel q π θ hθ
  let A := r.left.map q
  let ρ := Direct.read q π e θ hθ clip hc E f hf
  have hu : (listGroup s).map u = Direct.source π A :=
    Direct.kernelInput_image q π θ hθ r M
  have he (i : I) : listGroup (rowKernel r θ M clip N V i) = listGroup s ⊓ (ρ i).ker :=
    restriction_exact s N _ f (ρ i) (fun _ _ => rfl) hN _ _
      (V.restrict θ.ker).faithful V.faithful
  have hr := Direct.reads q π e θ hθ clip hc E f hf
  intro i j
  rw [classes,same_iff,he,he]
  constructor
  · intro h
    ext x
    obtain ⟨y,hy,hyx⟩ := hu.ge x.property
    change y ∈ listGroup s at hy
    have eq := SetLike.ext_iff.mp h y
    rw [mem_inf,mem_inf,and_iff_right hy,and_iff_right hy,MonoidHom.mem_ker,
      MonoidHom.mem_ker] at eq
    rw [Direct.block_iff,Direct.block_iff,← hyx,← hr,← hr]
    exact eq
  intro h
  ext y
  rw [mem_inf,mem_inf]
  apply and_congr_right
  intro hy
  let x : Direct.source π A := ⟨u y,hu.le (mem_map_of_mem _ hy)⟩
  have eq := SetLike.ext_iff.mp h x
  rw [Direct.block_iff,Direct.block_iff] at eq
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact (hr j y).trans (eq.trans (hr i y).symm)

end GI.Abelian.Preliminary.Cover
