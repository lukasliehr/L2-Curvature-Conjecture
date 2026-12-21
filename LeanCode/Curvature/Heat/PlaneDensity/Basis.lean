import Curvature.Heat.Plane.Metric
import Curvature.Analysis.Partition
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Density from smooth multiples of a local orthonormal basis

For `st:heat-a:form-domain`(2), use the Borel measure of the plane
directly. Smooth compact approximation in the fixed target first reduces
to a compactly supported class. A finite partition then localizes the
class to orthonormal frames. Smooth approximation of the scalar
coefficients suffices even though the frame vectors in fixed Borel
coordinates need only be measurable.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold

noncomputable section

namespace Curvature.Heat.Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}

/-- A local orthonormal basis, cut off to length at most one globally.
In the given Borel coordinates, smooth scalar multiples are represented
by elements of the test subspace `D`. -/
structure TestBasis (ι : Type*) [Fintype ι] (D : Submodule ℂ (Lp E p μ)) (a : X) where
  U : Set X
  isOpen : IsOpen U
  mem : a ∈ U
  w : ι → X → E
  measurable : ∀ i, AEStronglyMeasurable (w i) μ
  bound : ∀ i x, ‖w i x‖ ≤ 1
  basis : ∀ x ∈ U, ∃ b : OrthonormalBasis ι ℂ E, ∀ i, b i = w i x
  tests : ∀ i (g : X → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
    ∃ t ∈ D, ⇑t =ᵐ[μ] fun x => g x • w i x

namespace TestBasis

variable {ι : Type*} [Fintype ι] {D : Submodule ℂ (Lp E p μ)} {a : X}

/-- Membership in the closed test space for an actual representative. -/
private def Approx (D : Submodule ℂ (Lp E p μ)) (f : X → E) : Prop :=
  ∃ t ∈ D.topologicalClosure, ⇑t =ᵐ[μ] f

private theorem sum_approx {f : ι → X → E} (h : ∀ i, Approx D (f i)) :
    Approx D (fun x => ∑ i, f i x) := by
  unfold Approx at h
  choose t ht he using h
  refine ⟨∑ i, t i, Submodule.sum_mem _ (fun i _ => ht i), ?_⟩
  apply (Lp.coeFn_fun_finsetSum Finset.univ t).trans
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

variable [IsFiniteMeasureOnCompacts μ] (B : TestBasis ι D a)

private theorem smul_approx (hp : p ≠ ⊤) (i : ι) {g : X → ℂ} (hg : MemLp g p μ) :
    Approx D (fun x => g x • B.w i x) := by
  have hm : MemLp (fun x => g x • B.w i x) p μ := by
    refine hg.mono (hg.1.smul (B.measurable i)) (.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (B.bound i x)
  refine ⟨hm.toLp _,?_,hm.coeFn_toLp⟩
  change hm.toLp _ ∈ closure (D : Set (Lp E p μ))
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).mpr fun ε hε => ?_
  obtain ⟨φ,hφ,hc,he⟩ := hg.exist_eLpNorm_sub_le hp (Fact.out : 1 ≤ p) hε
  obtain ⟨t,ht,ht'⟩ := B.tests i φ hc hφ
  refine ⟨t,ht,?_⟩
  rw [Metric.mem_closedBall, dist_comm, Lp.dist_def,
    ← ENNReal.le_ofReal_iff_toReal_le
      ((Lp.memLp (hm.toLp _)).sub (Lp.memLp t)).eLpNorm_ne_top hε.le]
  refine (eLpNorm_mono_ae ?_).trans he
  filter_upwards [hm.coeFn_toLp,ht'] with x hx hy
  rw [Pi.sub_apply,hx,hy,← sub_smul,norm_smul,Pi.sub_apply]
  exact mul_le_of_le_one_right (norm_nonneg _) (B.bound i x)

private theorem piece_approx (hp : p ≠ ⊤) {f : X → E} (hf : MemLp f p μ)
    (ρ : X → ℝ) (hc : Continuous ρ) (hr : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    (hs : tsupport ρ ⊆ B.U) : Approx D (fun x => (ρ x : ℂ) • f x) := by
  let c (i : ι) (x : X) := (ρ x : ℂ) * ⟪B.w i x,f x⟫_ℂ
  have hm (i : ι) : MemLp (c i) p μ := by
    refine hf.mono ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul
      ((B.measurable i).inner hf.1)) (.of_forall fun x => ?_)
    have hρ : ‖(ρ x : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr x).1] using (hr x).2
    dsimp only [c]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hρ).trans
      ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (B.bound _ _)))
  have he : (fun x => (ρ x : ℂ) • f x) =
      fun x => ∑ i, c i x • B.w i x := by
    funext x
    by_cases hx : x ∈ B.U
    · obtain ⟨b,hb⟩ := B.basis x hx
      simp only [c,← hb,mul_smul,← Finset.smul_sum,b.sum_repr']
    · have h₀ : ρ x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
      simp [c,h₀]
  rw [he]
  exact sum_approx (f := fun i x => c i x • B.w i x) fun i => B.smul_approx hp i (hm i)

/-- The argument also covers an empty frame in a zero-dimensional fibre. -/
theorem dense (D : Submodule ℂ (Lp E p μ)) (hp : p ≠ ⊤)
    (basis : ∀ a, TestBasis ι D a) : Dense (D : Set (Lp E p μ)) := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hd : Dense {t : Lp E p μ | ∃ f : X → E,
      ⇑t =ᵐ[μ] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f} :=
    Lp.dense_hasCompactSupport_contDiff hp
  intro u
  refine closure_minimal ?_ D.isClosed_topologicalClosure (hd u)
  rintro t ⟨f,ht,hs,hc⟩
  have hm : MemLp f p μ := hc.continuous.memLp_of_hasCompactSupport hs
  obtain ⟨n,j,ρ,_,hr,hρ,_,W,_,hW,he⟩ :=
    finite_smooth_partition 𝓘(ℝ,X) (show IsCompact (tsupport f) from hs)
      (fun a => (basis a).U) (fun a => (basis a).isOpen)
      (fun x _ => mem_iUnion.mpr ⟨x,(basis x).mem⟩)
  have hsum : Approx D (fun x => ∑ i, (ρ i x : ℂ) • f x) :=
    sum_approx (f := fun i x => (ρ i x : ℂ) • f x) fun i =>
      (basis (j i)).piece_approx hp hm (ρ i) (ρ i).contMDiff.continuous (hr i) (hρ i).2
  obtain ⟨v,hv,hv'⟩ := hsum
  suffices t = v by rwa [this]
  apply Lp.ext
  apply ht.trans
  apply EventuallyEq.trans _ hv'.symm
  filter_upwards with x
  by_cases hx : x ∈ tsupport f
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, he x (hW hx), Complex.ofReal_one, one_smul]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end TestBasis
end Curvature.Heat.Plane
