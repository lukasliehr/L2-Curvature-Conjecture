import Curvature.Optical.Cylinder.Smooth
import Curvature.Optical.Cylinder.Parts

/-!
# The initial gradient is determined by the tensor

Finish the cap space of `st:first-optical:cylinder-def`. Integration by
parts against a compact test gives an L² adjoint, using smoothness of
the connection entries on the initial section. The closed gradient
graph is therefore the graph of an operator.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀)

local notation "μ" => A.area 0

/-- The connection entries on the initial section. -/
def capOmega (a : Fin 2) (i j : Fin 3) (x : X) := A.omega (0,x) (0,A.axes (0,x) a) i j

theorem capOmega_smooth (a : Fin 2) (i j : Fin 3) : ContDiff ℝ ∞ (A.capOmega a i j) :=
  (A.omega_smooth (contDiffOn_const.prodMk (A.axes_smooth a)) i j).comp_contDiff
    (contDiff_const.prodMk contDiff_id) fun _ => ⟨left_mem_Icc.mpr A.time.1.le,trivial⟩

/-- The formal adjoint of the cap gradient on one compact test. -/
def capAdjoint (φ : X → ℝ) (v : DerivativeList) (x : X) : PairList :=
  WithLp.toLp 2 fun p => ∑ a, v (a,p) * A.adjointTest φ a x -
    φ x * ∑ a, ∑ i, (v (a,i,p.2) * A.capOmega a i p.1 x + v (a,p.1,i) * A.capOmega a i p.2 x)

variable {φ : X → ℝ}

theorem capAdjoint_memLp (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : DerivativeList) :
    MemLp (A.capAdjoint φ v) 2 μ := by
  letI := A.area_finite (left_mem_Icc.mpr A.time.1.le)
  have hu : Continuous (A.capAdjoint φ v) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
    refine (continuous_finsetSum _ fun a _ => continuous_const.mul
      (A.adjointTest_smooth hd a).continuous).sub (hd.continuous.mul
        (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ => ?_))
    exact (continuous_const.mul (A.capOmega_smooth a i p.1).continuous).add
      (continuous_const.mul (A.capOmega_smooth a i p.2).continuous)
  refine hu.memLp_of_hasCompactSupport (HasCompactSupport.intro
    (K := (⋃ a, tsupport (A.adjointTest φ a)) ∪ tsupport φ)
    ((isCompact_iUnion fun a => A.adjointTest_compact hc a).union hc) fun x hx => ?_)
  have h₁ (a : Fin 2) : A.adjointTest φ a x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (Or.inl (mem_iUnion.mpr ⟨a,h⟩))
  have h₂ : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (Or.inr h)
  ext p
  simp [capAdjoint,h₁,h₂]

theorem cap_parts (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : DerivativeList)
    {F : X → PairList} (hF : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    (∫ x, ⟪φ x • v,A.capGradient F x⟫ ∂μ) = ∫ x, ⟪A.capAdjoint φ v x,F x⟫ ∂μ := by
  letI := A.area_finite (left_mem_Icc.mpr A.time.1.le)
  let f (p : Fin 3 × Fin 3) (x : X) := F x p
  let L (p : Fin 3 × Fin 3) : PairList →L[ℝ] ℝ := EuclideanSpace.proj p
  have hf (p) : ContDiff ℝ ∞ (f p) := (L p).contDiff.comp hF
  have hs (p) : HasCompactSupport (f p) := hk.comp_left (g := L p) (map_zero _)
  have hD (p x y) : fderiv ℝ F x y p = fderiv ℝ (f p) x y :=
    (DFunLike.congr_fun (((L p).hasFDerivAt.comp x
      (hF.differentiable (by simp) x).hasFDerivAt).fderiv) y).symm
  let d (w : Fin 2 × Fin 3 × Fin 3) (x : X) :=
    φ x * fderiv ℝ (f w.2) x (A.axes (0,x) w.1)
  let e (w : Fin 2 × Fin 3 × Fin 3) (x : X) := A.adjointTest φ w.1 x * f w.2 x
  let b (x : X) := φ x * ∑ p, f p x * ∑ a, ∑ i,
    (v (a,i,p.2) * A.capOmega a i p.1 x + v (a,p.1,i) * A.capOmega a i p.2 x)
  have hdi (w) : Integrable (d w) μ :=
    (hd.continuous.mul (((hf w.2).continuous_fderiv (by simp)).clm_apply
      (A.axes_section (left_mem_Icc.mpr A.time.1.le) w.1).continuous)).integrable_of_hasCompactSupport
        hc.mul_right
  have hei (w) : Integrable (e w) μ :=
    ((A.adjointTest_smooth hd w.1).continuous.mul (hf w.2).continuous).integrable_of_hasCompactSupport
      (A.adjointTest_compact hc w.1).mul_right
  have hbi : Integrable b μ := by
    refine (hd.continuous.mul (continuous_finsetSum _ fun p _ => (hf p).continuous.mul
      (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ => ?_))).integrable_of_hasCompactSupport
        hc.mul_right
    exact (continuous_const.mul (A.capOmega_smooth a i p.1).continuous).add
      (continuous_const.mul (A.capOmega_smooth a i p.2).continuous)
  have hl (x) : ⟪φ x • v,A.capGradient F x⟫ = ∑ w, v w * d w x - b x := by
    rw [PiLp.inner_apply]
    simp only [capGradient,PiLp.smul_apply,smul_eq_mul,RCLike.inner_apply,conj_trivial,hD]
    simp only [d,b,f,capOmega,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three]
    ring
  have hr (x) : ⟪A.capAdjoint φ v x,F x⟫ = ∑ w, v w * e w x - b x := by
    rw [PiLp.inner_apply]
    simp only [capAdjoint,RCLike.inner_apply,conj_trivial]
    simp only [e,b,f,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three]
    ring
  simp_rw [hl,hr]
  rw [integral_sub (integrable_finsetSum _ fun w _ => (hdi w).const_mul _) hbi,
    integral_sub (integrable_finsetSum _ fun w _ => (hei w).const_mul _) hbi,
    integral_finsetSum _ fun w _ => (hdi w).const_mul _,
    integral_finsetSum _ fun w _ => (hei w).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_const_mul,integral_const_mul]
  exact congrArg _ (A.axis_parts hd hc w.1 (hf w.2) (hs w.2))

/-- The closed gradient is a function of the tensor. The first projection
identifies the graph with the initial space without choosing a gradient. -/
theorem cap_injective : InjOn (fun w : A.GraphPair => w.ofLp.1) A.capGraph :=
  A.cap_injective_of_parts fun _ hd hc v =>
    ⟨A.capAdjoint _ v,A.capAdjoint_memLp hd hc v,fun _ hF hk => A.cap_parts hd hc v hF hk⟩

theorem firstSpace_unique {f : A.AreaClass} (hf : f ∈ A.firstSpace) :
    ∃! w : A.GraphPair, w ∈ A.capGraph ∧ w.ofLp.1 = f := by
  obtain ⟨w,hw,he⟩ := hf
  exact ⟨w,⟨hw,he⟩,fun z hz => A.cap_injective hz.1 hw (hz.2.trans he.symm)⟩

end Curvature.Optical.Cylinder.Data
