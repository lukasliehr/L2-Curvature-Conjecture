import Curvature.Initial.Structure.Commutator.Scalar
import Curvature.Initial.Structure.Reduction.Dual

/-!
# The intrinsic vector in the divergence formula

Lemma 53.5 (`st:x3-067:leaf-commutators`).
Raise the one-form on the leaf and use the actual inclusion
to identify the corresponding ambient vector.
-/

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {f : M → ℝ}

theorem smooth_B : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField D.B) U := by
  apply Optical.regular_of_values _ D.open_set
  intro W ho hw X hX
  refine ((D.smooth_lapse.mono hw).mul (Optical.smooth_pair D.metric.toSmoothMetric ho
    (D.metric.toSmoothMetric.cov_smooth ho (D.smooth_proj ho hw (hX 0))
      (D.smooth_normal.mono hw)) (D.smooth_proj ho hw (hX 1)))).congr ?_
  intro r _
  letI := tangent_finite I r
  rw [Tensor.ofFormField,Optical.value_bilinear]
  rfl

theorem smooth_Bgrad (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    SmoothOn (fun p => D.raisedB p (dP g u f p)) U := by
  have hc := D.metric.toSmoothMetric.cov_smooth D.open_set (D.smooth_dP hf) D.smooth_normal
  refine (D.smooth_lapse.smul_section hc).congr ?_
  intro r hr
  have hh := D.derivative_normal_tangent hr (D.proj_tangent hr (gradient I g f r))
  change (⟨r,lapse g u r • D.shape r (dP g u f r)⟩ : TangentBundle I M) =
    ⟨r,lapse g u r • D.metric.vectorDerivative (normal g u) r (dP g u f r)⟩
  rw [dP,hh]

theorem raised_gradient (s : ℝ) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∃ Y : TangentField Plane (level U u s), SmoothOn Y univ ∧
      (∀ y, D.incl s y (Y y) = D.raisedB y.val (dP g u f y.val)) ∧
      ∀ y, D.adjustedDiv (fun p => D.raisedB p (dP g u f p)) y.val =
        D.testDivergence (Tensor.ofFormField D.B) s (dP g u f) y := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  let Z := dP g u f
  let T := Tensor.ofFormField D.B
  let F := D.testOneForm T s Z
  let h := D.riemannian s
  let Y : TangentField Plane (level U u s) :=
    fun q => (h.flat q).symm (Tensor.oneFormEquiv _ (F q))
  have hs : SmoothOn Y univ := by
    let R := (h.toSmoothMetric.lowerSlot (0 : Fin 1) (0 : Fin 1)).symm F
    have hr : Tensor.RegularOn (finBasis ℝ Plane) ∞ R univ :=
      h.toSmoothMetric.smooth_raiseSlot _ 0 0
        (D.testOneForm_smooth T s Z D.smooth_B (D.smooth_dP hf))
    have he : Tensor.vectorFieldEquiv Plane (level U u s) R = Y := by
      funext q
      letI := tangent_finite J q
      exact Reduction.raise_oneForm (h.flat q) (F q)
    rw [← he]
    exact Tensor.smooth_vectorFieldEquiv _ isOpen_univ hr
  have ht (r : M) (hr : r ∈ U) : mvfderiv I u r (D.raisedB r (Z r)) = 0 := by
    change mvfderiv I u r (lapse g u r • D.shape r (Z r)) = 0
    rw [map_smul,D.shape_tangent hr,smul_zero]
  have hi (q : level U u s) : D.incl s q (Y q) = D.raisedB q.val (Z q.val) := by
    obtain ⟨w,hw⟩ := (D.tangent_iff s q _).mpr (ht q.val q.property.1)
    suffices Y q = w by rw [this,hw]
    apply h.nondegenerate q
    ext v
    change D.gamma s q ((h.flat q).symm (Tensor.oneFormEquiv _ (F q))) v =
      g q.val (D.incl s q w) (D.incl s q v)
    rw [hw,D.raisedB_lower,D.B_symm q.property.1]
    have hb : D.gamma s q ((h.flat q).symm (Tensor.oneFormEquiv _ (F q))) v =
        Tensor.oneFormEquiv _ (F q) v := h.sharp_apply _ _
    rw [hb]
    refine (D.oneForm_test T s Z q v).trans ?_
    letI := tangent_finite I q.val
    exact Optical.bilinear_ofBilinear _ _ _
  refine ⟨Y,hs,hi,fun x => ?_⟩
  rw [D.testDivergence_eq_divForm s Z T D.smooth_B (D.smooth_dP hf) x]
  exact D.adjusted_divergence s x (D.smooth_Bgrad hf) ht Y
    (hs.contMDiffAt univ_mem) (.of_forall hi)

theorem adjusted_Bgrad (s : ℝ) (x : level U u s) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    D.adjustedDiv (fun p => D.raisedB p (dP g u f p)) x.val =
      D.testDivergence (Tensor.ofFormField D.B) s (dP g u f) x := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  obtain ⟨_,_,_,h⟩ := D.raised_gradient s hf
  exact h x

/-- An intrinsic leaf vector with the prescribed image under the
inclusion, for the exact divergence on the right of the first formula. -/
theorem leaf_flux (s : ℝ) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∃ F : TangentField Plane (level U u s), SmoothOn F univ ∧
      (∀ y, D.incl s y (F y) = D.flux f y.val) ∧
      ∀ y, act (transport g u) (D.levelLaplace f) y.val -
        D.levelLaplace (act (transport g u) f) y.val =
        D.div s F y - D.c y.val * D.leafLaplace s f y := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  obtain ⟨Y,hY,hi,_⟩ := D.raised_gradient s hf
  let X := D.grad s (f ∘ Subtype.val)
  let c₀ : level U u s → ℝ := D.c ∘ Subtype.val
  let F : TangentField Plane (level U u s) := c₀ • X - (fun _ : level U u s => (2:ℝ)) • Y
  have hc : ContMDiffOn J 𝓘(ℝ,ℝ) ∞ c₀ univ :=
    D.smooth_c.comp (D.embedded s).inclusion_smooth.contMDiffOn (fun z _ => z.property.1)
  have hX : SmoothOn X univ := Optical.smooth_gradient
    (D.riemannian s).toSmoothMetric isOpen_univ
    (hf.comp (D.embedded s).inclusion_smooth.contMDiffOn (fun z _ => z.property.1))
  have hs : SmoothOn F univ :=
    (hc.smul_section hX).sub_section ((contMDiffOn_const (c := (2:ℝ))).smul_section hY)
  have he (y) : D.incl s y (F y) = D.flux f y.val := by
    change D.incl s y (D.c y.val • D.grad s (f ∘ Subtype.val) y - (2:ℝ) • Y y) = _
    rw [map_sub,map_smul,map_smul,hi,D.grad_eq_proj s hf]
    rfl
  have ht : SmoothOn (D.flux f) U :=
    (D.smooth_c.smul_section (D.smooth_dP hf)).sub_section
      ((contMDiffOn_const (c := (2:ℝ))).smul_section (D.smooth_Bgrad hf))
  have hv (r : M) (hr : r ∈ U) : mvfderiv I u r (D.flux f r) = 0 := by
    change mvfderiv I u r (D.c r • proj g u r (gradient I g f r) -
      (2:ℝ) • lapse g u r • D.shape r (dP g u f r)) = 0
    rw [map_sub,map_smul,map_smul,map_smul,D.proj_tangent hr,D.shape_tangent hr,
      smul_zero,smul_zero,smul_zero,sub_zero]
  refine ⟨F,hs,he,fun y => ?_⟩
  rw [D.transport_laplace y.property.1 hf,D.adjusted_divergence s y ht hv
    F (hs.contMDiffAt univ_mem) (.of_forall he),D.levelLaplace_eq]

end Curvature.Initial.LocalLevels.Data
