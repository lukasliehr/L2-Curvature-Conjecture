import Curvature.Geometry.InclusionScaling.Basic
import Curvature.DivCurl.Vacuum.Change

/-!
# Smoothness of the second form through an ambient face

For `st:fd008-1:second-form` and `st:sequence:scaling`, work directly
with coordinates along the inclusion. Differentiating the transition
of the normal components produces the term cancelled by the connection
transformation law. A single ambient metric extension then represents
each component of the second form on an open spatial neighbourhood.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Hypersurface.Spacelike

open Chart DivCurl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : Spacelike (E := E) g j T o)
    {ψ : E → M} {x : E} {a : N} {G : F → Form F} {V : Set F}

local notation "I" => 𝓘(ℝ, E)

include h in
private theorem position_deriv (hψ : MDifferentiableAt I I ψ x)
    (ha : j (ψ x) ∈ (extChartAt J a).source) (u : E) :
    fderiv ℝ (extChartAt J a ∘ j ∘ ψ) x u =
      chartD J a (j (ψ x)) (mfderiv I J j (ψ x) (mfderiv I I ψ x u)) := by
  have hc : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J a) ((j ∘ ψ) x) :=
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source J]; exact ha)
  have hj := h.smooth.mdifferentiable (by simp)
  have he := mfderiv_comp x hc ((hj _).comp x hψ)
  rw [mfderiv_eq_fderiv,mfderiv_comp x (hj _) hψ] at he
  exact DFunLike.congr_fun he u

/-- The coordinate connection formula for any parametrization of
the source, with the ambient chart fixed independently of the point. -/
private theorem derivative_chart (hψ : MDifferentiableAt I I ψ x)
    (A : MetricRepresentative J g a (j (ψ x)) G V) (u : E) :
    let f := extChartAt J a ∘ j ∘ ψ
    let B := fun y => chartD J a (j (ψ y)) (T (ψ y))
    chartD J a (j (ψ x)) (derivativeAlong I J h.ambient.toSmoothMetric j T (ψ x)
      (mfderiv I I ψ x u)) =
      fderiv ℝ B x u + christoffel G (f x) (fderiv ℝ f x u) (B x) := by
  intro f B
  let c := j (ψ x)
  let Y := extChartAt J c ∘ j ∘ ψ
  let Z := fun y => chartD J c (j (ψ y)) (T (ψ y))
  obtain ⟨_,C⟩ := h.ambient.representative_spec c
  obtain ⟨φ,W,R⟩ := h.atlas c c a C.source A.source
  obtain ⟨D,hx,P⟩ := R.metric_pullback C A (mdifferentiable_id («I» := J)) rfl
    (by intro z v w; rw [mfderiv_id]; rfl)
  have hc : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J c) c :=
    mdifferentiableAt_extChartAt (mem_chart_source K _)
  have hj := h.smooth.mdifferentiable (by simp)
  have hy : MDifferentiableAt I 𝓘(ℝ, F) Y x := hc.comp x ((hj _).comp x hψ)
  have hn := ((h.normal_smooth c).contMDiffAt
    (h.smooth.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' C.source))).mdifferentiableAt (by simp)
  have hz : MDifferentiableAt I 𝓘(ℝ, F) Z x := hn.comp x hψ
  have hφ (z : N) (hs : z ∈ (extChartAt J c).source) (hw : extChartAt J c z ∈ W)
      (v : TangentSpace J z) :
      fderiv ℝ φ (extChartAt J c z) (chartD J c z v) = chartD J a z v := by
    have H := R.deriv hs hw (mdifferentiable_id («I» := J) z) v
    rw [mfderiv_id] at H
    exact H
  have he : (fun y => fderiv ℝ φ (Y y) (Z y)) =ᶠ[𝓝 x] B := by
    filter_upwards [((hj _).comp x hψ).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' C.source),
      hy.continuousAt.preimage_mem_nhds (R.isOpen.mem_nhds R.mem)] with y hy' hw
    exact hφ _ hy' hw _
  have hx' : Y x ∈ (extChartAt J c).target ∩ D := hx
  have H := P.along_change hx' (mdifferentiableAt_iff_differentiableAt.mp hy)
    (mdifferentiableAt_iff_differentiableAt.mp hz) he u
  have hY : fderiv ℝ Y x u = chartD J c c (mfderiv I J j (ψ x) (mfderiv I I ψ x u)) :=
    h.position_deriv hψ C.source u
  have hZ : fderiv ℝ Z x u =
      mfderiv I 𝓘(ℝ, F) (fun q => chartD J c (j q) (T q)) (ψ x) (mfderiv I I ψ x u) := by
    change fderiv ℝ ((fun q => chartD J c (j q) (T q)) ∘ ψ) x u = _
    rw [← mfderiv_eq_fderiv,mfderiv_comp _ hn hψ]
    rfl
  have hF : fderiv ℝ f x u = chartD J a c (mfderiv I J j (ψ x) (mfderiv I I ψ x u)) :=
    h.position_deriv hψ A.source u
  have hcenter : fderiv ℝ Z x u + christoffel (h.ambient.representative c) (Y x)
      (fderiv ℝ Y x u) (Z x) = chartD J c c
      (derivativeAlong I J h.ambient.toSmoothMetric j T (ψ x) (mfderiv I I ψ x u)) := by
    rw [hY,hZ,derivativeAlong,ContinuousLinearMap.comp_apply]
    exact ((chartD_invertible J C.source).self_apply_inverse _).symm
  rw [hcenter,hY] at H
  change fderiv ℝ φ (extChartAt J c c) (chartD J c c _) = fderiv ℝ B x u +
    christoffel G (φ (extChartAt J c c)) (fderiv ℝ φ (extChartAt J c c) (chartD J c c _)) (B x) at H
  rw [hφ _ C.source R.mem,hφ _ C.source R.mem,R.agrees _ C.source R.mem] at H
  rw [hF]
  exact H

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem source_inverse {m : M} (hx : x ∈ (extChartAt I m).target) (v : E) :
    (chartD I m ((extChartAt I m).symm x)).inverse v =
      mfderiv I I (extChartAt I m).symm x v := by
  let χ := extChartAt I m
  have hh : χ.symm x ∈ χ.source := χ.map_target hx
  have hi := chartD_invertible I hh
  have h₁ : MDifferentiableAt I I χ (χ.symm x) :=
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source I]; exact hh)
  have hχ : ContMDiffOn I I ∞ χ.symm χ.target := contMDiffOn_extChartAt_symm m
  have h₂ : MDifferentiableAt I I χ.symm x :=
    (hχ.contMDiffAt ((isOpen_extChartAt_target _).mem_nhds hx)).mdifferentiableAt (by simp)
  have he : χ ∘ χ.symm =ᶠ[𝓝 x] id :=
    ((isOpen_extChartAt_target _).eventually_mem hx).mono fun _ hz => χ.right_inv hz
  have hd := he.mfderiv_eq («I» := I) (I' := I)
  rw [mfderiv_comp _ h₁ h₂,mfderiv_id] at hd
  apply hi.injective
  rw [hi.self_apply_inverse]
  exact (DFunLike.congr_fun hd v).symm

/-- Smoothness for all ordered jet constructions on the source. It holds
for arbitrary bases and does not use a field equation on either manifold. -/
theorem k_regular {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    Coarea.RegularTensor I b ∞ (Tensor.ofFormField h.k) := by
  intro m y hy i l
  let ψ := (extChartAt I m).symm
  let a := j (ψ y)
  obtain ⟨G,V,A⟩ := h.ambient.local_extension a a (mem_extChartAt_source _)
  let U := (extChartAt I m).target ∩ ψ ⁻¹' (j ⁻¹' (extChartAt J a).source)
  let f := extChartAt J a ∘ j ∘ ψ
  let B := fun z => chartD J a (j (ψ z)) (T (ψ z))
  let O := U ∩ f ⁻¹' V
  have hp : ContMDiffOn I I ∞ ψ (extChartAt I m).target := contMDiffOn_extChartAt_symm _
  have hx : ContMDiffOn J 𝓘(ℝ, F) ∞ (extChartAt J a) (extChartAt J a).source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have ho : IsOpen U := hp.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_target _)
    ((isOpen_extChartAt_source _).preimage h.smooth.continuous)
  have hf : ContDiffOn ℝ ∞ f U := contMDiffOn_iff_contDiffOn.mp
    (hx.comp (h.smooth.comp_contMDiffOn (hp.mono inter_subset_left)) inter_subset_right)
  have hB : ContDiffOn ℝ ∞ B U := contMDiffOn_iff_contDiffOn.mp
    ((h.normal_smooth a).comp (hp.mono inter_subset_left) inter_subset_right)
  have hO : IsOpen O := hf.continuousOn.isOpen_inter_preimage ho A.metric.isOpen
  have hyO : y ∈ O := ⟨⟨hy,A.source⟩,A.mem⟩
  let v := b (l 0)
  let w := b (l 1)
  let N := fun z => fderiv ℝ B z v + christoffel G (f z) (fderiv ℝ f z v) (B z)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
    (hf.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).mono inter_subset_left
  have hd' : ContDiffOn ℝ ∞ (fderiv ℝ B) O :=
    (hB.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).mono inter_subset_left
  have hΓ := A.metric.smooth_christoffel.comp (s := O) (hf.mono inter_subset_left)
    inter_subset_right
  have hn : ContDiffOn ℝ ∞ N O := (hd'.clm_apply contDiffOn_const).add
    ((hΓ.clm_apply (hd.clm_apply contDiffOn_const)).clm_apply (hB.mono inter_subset_left))
  have hg := A.metric.smooth.comp (s := O) (hf.mono inter_subset_left) inter_subset_right
  refine ⟨fun z => -G (f z) (N z) (fderiv ℝ f z w),O,hO,hyO,
    ((hg.clm_apply hn).clm_apply (hd.clm_apply contDiffOn_const)).neg,fun z hz => ?_⟩
  have hψ := (hp.contMDiffAt ((isOpen_extChartAt_target _).mem_nhds hz.1)).mdifferentiableAt
    (by simp)
  have C : MetricRepresentative J g a (j (ψ z)) G V :=
    ⟨hz.2.1.2,hz.2.2,A.metric,A.agrees⟩
  letI := tangent_finite I (ψ z)
  unfold Coarea.tensorEntry Tensor.ofFormField
  rw [Tensor.ofBilinear_apply]
  change -G (f z) (N z) (fderiv ℝ f z w) =
    h.k (ψ z) ((chartD I m (ψ z)).inverse v) ((chartD I m (ψ z)).inverse w)
  rw [source_inverse hz.1,source_inverse hz.1,h.k_apply]
  have he : chartD J a (j (ψ z)) (derivativeAlong I J h.ambient.toSmoothMetric j T (ψ z)
      (mfderiv I I ψ z v)) = N z := h.derivative_chart hψ C v
  have ht : fderiv ℝ f z w =
      chartD J a (j (ψ z)) (mfderiv I J j (ψ z) (mfderiv I I ψ z w)) :=
    h.position_deriv hψ C.source w
  rw [← he,ht]
  exact congrArg Neg.neg (C.eval C.source C.mem _ _)

end Curvature.Hypersurface.Spacelike
