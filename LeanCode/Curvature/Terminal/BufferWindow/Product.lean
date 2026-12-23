import Curvature.Coulomb.Data.Leaves
import Curvature.Geometry.BorelNorm.Jets
import Curvature.Terminal.WindowBounds.Spacetime

/-!
# A compact time window of a normal product

For `st:fd198-2:buffer-data`. Let F be the smooth normal product of a spacetime over an interval J
and let K be an interval in J. The product map on `K × ℝ³` has smooth extensions through both caps,
its differential takes `(τ,v)` to `τnT + dX_s(v)`, and it preserves the clocks. For the pulled back
metric it is a local isometry. Hence the unit normals correspond, the vacuum equation holds on the
window, and the curvature with its covariant derivatives has the same observer lengths.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Topology Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.BufferWindow

open Bel (ChartPoint)
open Harmonic (X)
open Optical.Lapse.Labels (push push_apply ident ident_mem)
open Optical.NormalizedPhase.Interval (bwd bwd_smooth bwd_chart dι incl incl_mem incl_continuous
  incl_mdifferentiable slice)
open Optical.NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {J K : Time.Domain} {t : M → ℝ} {F : ℝ × X → M}
    (P : NormalLapse.Product (V := X) I g J t F) (hK : K.carrier ⊆ J.carrier)

include P hK

omit [IsManifold I ∞ M] in
/-- The product map has smooth extensions, at the caps of the window too. -/
theorem window_extensions : HasChartExtensions A I (F ∘ (incl : K × X → ChartPoint)) := by
  intro q a b hq hb
  have hJ (z : K × X) : (z.1 : ℝ) ∈ J.carrier := hK z.1.property
  obtain ⟨R,hR⟩ := P.chart ident ident_mem q.1 (hJ q) q.2 (mem_univ q.2) b hb
  refine ⟨R.f ∘ bwd a,bwd a ⁻¹' R.D,R.isOpen.preimage (bwd_smooth a).continuous,?_,
    R.smooth.comp (bwd_smooth a).contDiffOn (mapsTo_preimage _ _),fun z hz hW => ?_,
    fun z hz hW => ?_⟩
  · rw [mem_preimage,bwd_chart hq]
    exact hR
  · rw [mem_preimage,bwd_chart hz] at hW
    exact R.maps z.1 (hJ z) z.2 (mem_univ z.2) hW
  · rw [mem_preimage,bwd_chart hz] at hW
    rw [Function.comp_apply,bwd_chart hz]
    exact R.agrees z.1 (hJ z) z.2 (mem_univ z.2) hW

omit [IsManifold I ∞ M] in
theorem window_continuous : Continuous (F ∘ (incl : K × X → ChartPoint)) :=
  P.embedding.continuous.comp (f := fun q : K × X => ((⟨q.1,hK q.1.property⟩ : J),q.2))
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk continuous_snd)

theorem window_smooth : ContMDiff A I ∞ (F ∘ (incl : K × X → ChartPoint)) :=
  (window_extensions P hK).smooth_of_continuous (window_continuous P hK)

/-- The differential of the product map is the push of the normal coordinates. -/
theorem window_deriv (q : K × X) (v : TangentSpace A q) :
    mfderiv A I (F ∘ incl) q v = push I g t F (incl q) (dι q v) := by
  have hq : (q.1 : ℝ) ∈ J.carrier := hK q.1.property
  have hb := mem_extChartAt_source (I := I) (F (incl q))
  obtain ⟨R,hR⟩ := P.chart ident ident_mem q.1 hq q.2 (mem_univ q.2) _ hb
  refine (chartD_invertible I hb).injective ?_
  refine Eq.trans ?_ (WindowBounds.push_rep P R (z := incl q) hq hR (dι q v)).symm
  have he : extChartAt I (F (incl q)) ∘ (F ∘ incl) =ᶠ[𝓝 q] R.f ∘ incl := by
    filter_upwards [(R.isOpen.preimage incl_continuous).mem_nhds
      (show q ∈ incl ⁻¹' R.D from hR)] with y hy
    exact (R.agrees y.1 (hK y.1.property) y.2 (mem_univ y.2) hy).symm
  have hd := he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,E))
  have hF := (window_smooth P hK).mdifferentiable (by simp) q
  have hα : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I (F (incl q))) (F (incl q)) :=
    mdifferentiableAt_extChartAt (mem_chart_source H _)
  have hR' : MDifferentiableAt 𝓘(ℝ,ChartPoint) 𝓘(ℝ,E) R.f (incl q) :=
    ((R.smooth.contDiffAt (R.isOpen.mem_nhds hR)).differentiableAt (by simp)).mdifferentiableAt
  rw [mfderiv_comp q hα hF,mfderiv_comp q hR' (incl_mdifferentiable q).mdifferentiableAt,
    mfderiv_eq_fderiv] at hd
  exact DFunLike.congr_fun hd v

omit [IsManifold I ∞ M] in
/-- The product map takes the clock of the window to the time function. -/
theorem window_clock : t ∘ (F ∘ (incl : K × X → ChartPoint)) = cutClock K :=
  funext fun q => P.level q.1 (hK q.1.property) q.2

omit [IsManifold I ∞ M] hK in
theorem window_dimension : finrank ℝ (ℝ × X) = finrank ℝ E := by
  rw [P.dimension,finrank_prod,finrank_self,P.spatial]

section Metric

variable (S : SlabMetric K) (hS : ∀ z ∈ S.slab, ∀ u v, S.metric z u v =
  g (F z) (push I g t F z u) (push I g t F z v))

include hS

/-- The product map is a local isometry for the pulled back metric. -/
theorem window_metric (q : K × X) (u v : TangentSpace A q) : S.field q u v =
    g (F (incl q)) (mfderiv A I (F ∘ incl) q u) (mfderiv A I (F ∘ incl) q v) := by
  rw [SlabMetric.field_apply,hS _ (incl_mem q),window_deriv P hK,window_deriv P hK]

/-- The unit normals correspond. -/
theorem window_normal (q : K × X) : mfderiv A I (F ∘ incl) q (Coulomb.Leaf.T S q) =
    normal I g t (F (incl q)) :=
  S.lorentzian.toSmoothMetric.normal_map P.metric.toSmoothMetric
    ((window_smooth P hK).mdifferentiable (by simp)) (window_extensions P hK) (window_dimension P)
    (window_metric P hK S hS) P.clock (fun _ => by rw [window_clock P hK]) q

/-- The vacuum equation holds on the window. -/
theorem window_vacuum (hv : P.metric.toSmoothMetric.Vacuum) :
    S.lorentzian.toSmoothMetric.Vacuum := by
  intro q
  ext v
  rw [S.lorentzian.toSmoothMetric.ricciJet_map P.metric.toSmoothMetric
    ((window_smooth P hK).mdifferentiable (by simp)) (window_extensions P hK) (window_dimension P)
    (window_metric P hK S hS),hv]
  rfl

/-- The curvature and its covariant derivatives have the same observer lengths, also on the slots
of the derivatives. -/
theorem window_curvature (j : ℕ) (r : K) (x : X) : Coulomb.Leaf.curvatureLength S r j x =
    P.metric.observerNorm (normal_unit (P.timelike (F (r,x))))
      (P.metric.toSmoothMetric.jetTensor j (F (r,x))) := by
  letI := tangent_finite A (slice r x)
  letI := tangent_finite I (F (r,x))
  let q : K × X := slice r x
  let b := finBasis ℝ (TangentSpace A q)
  let c := finBasis ℝ (TangentSpace I (F (r,x)))
  obtain ⟨_,hb⟩ := S.lorentzian.frame q
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  have h₁ : Coulomb.Leaf.curvatureLength S r j x ^ 2 =
      S.lorentzian.toSmoothMetric.observerSq j (Coulomb.Leaf.T S q) b := by
    rw [Coulomb.Leaf.curvatureLength,S.lorentzian.observerNorm_sq,
      S.lorentzian.observerSquared_covariant _ b,SmoothMetric.jetTensor,
      LinearEquiv.apply_symm_apply]
    rfl
  have h₂ : P.metric.observerNorm (normal_unit (P.timelike (F (r,x))))
      (P.metric.toSmoothMetric.jetTensor j (F (r,x))) ^ 2 =
        P.metric.toSmoothMetric.observerSq j (normal I g t (F (r,x))) c := by
    rw [P.metric.observerNorm_sq,P.metric.observerSquared_covariant _ c,SmoothMetric.jetTensor,
      LinearEquiv.apply_symm_apply]
    rfl
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [S.lorentzian.toSmoothMetric.observerSq_map P.metric.toSmoothMetric
    ((window_smooth P hK).mdifferentiable (by simp)) (window_extensions P hK) (window_dimension P)
    (window_metric P hK S hS) j (Coulomb.Leaf.T_unit S q) hb b c,window_normal P hK S hS q]
  rfl

end Metric

end Curvature.Terminal.BufferWindow
