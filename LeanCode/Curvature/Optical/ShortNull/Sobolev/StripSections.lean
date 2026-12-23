import Curvature.AngularCutoff.Metric.Regularized
import Curvature.Optical.ShortNull.Sobolev.StripCutoff
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The sixth norm from an initial fourth norm

Lemma `st:short-null:euclidean`. Lengths of functions with values in a real inner product space
and of sections of a real or Hermitian metric bundle have derivative lengths in the sense of
`StripMagnitude`. The bundle version is proved along a `C¹` map of the closed strip into the base,
so it applies on the closed strip as a manifold with boundary and on a transported chart.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open AngularCutoff.Metric (Compatible)
open Heat.Plane (X)
open Sobolev (axis classicalGradient)

variable {t₀ t₁ : ℝ}

local notation "μ₀" => Measure.restrict volume (Strip t₀ t₁)

/-- A linear map on the plane is bounded by the square sum over the two axes. -/
theorem plane_linear {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W] (Λ : X →ₗ[ℝ] W)
    (v : X) : ‖Λ v‖ ≤ ‖v‖ * √(∑ i, ‖Λ (axis i)‖ ^ 2) := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul,norm_smul]
  rw [EuclideanSpace.norm_eq]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v i‖) fun i => ‖Λ (axis i)‖

section Array
variable {G : Type*} [NormedAddCommGroup G]

/-- On the closed strip the spatial part of the derivative is the derivative at fixed time. -/
theorem strip_spatial [NormedSpace ℝ G] {F : ℝ × X → G}
    (hF : DifferentiableOn ℝ F (Strip t₀ t₁)) {z : ℝ × X} (hz : z ∈ Strip t₀ t₁) :
    HasFDerivAt (fun y => F (z.1,y))
      ((fderivWithin ℝ F (Strip t₀ t₁) z).comp (ContinuousLinearMap.inr ℝ ℝ X)) z.2 := by
  have h : HasFDerivWithinAt (fun y : X => (z.1,y)) (ContinuousLinearMap.inr ℝ ℝ X) univ z.2 :=
    (hasFDerivAt_prodMk_right z.1 z.2).hasFDerivWithinAt
  have hm : MapsTo (fun y : X => (z.1,y)) univ (Strip t₀ t₁) := fun y _ => ⟨hz.1,trivial⟩
  exact hasFDerivWithinAt_univ.mp ((hF z hz).hasFDerivWithinAt.comp z.2 h hm)

variable [InnerProductSpace ℝ G] {F : ℝ × X → G}

/-- A map that is `C¹` on the closed strip, with its time derivative and its spatial gradient. -/
theorem array_strip (hlt : t₀ < t₁) (hF : ContDiffOn ℝ 1 F (Strip t₀ t₁)) :
    StripMagnitude t₀ t₁ (fun z => ‖F z‖)
      (fun z => ‖fderivWithin ℝ F (Strip t₀ t₁) z ((1,0) : ℝ × X)‖)
      (fun z => ‖classicalGradient (fun y => F (z.1,y)) z.2‖) := by
  have hu : UniqueDiffOn ℝ (Strip t₀ t₁) := (uniqueDiffOn_Icc hlt).prod uniqueDiffOn_univ
  have hd := hF.differentiableOn one_ne_zero
  have hs (z) (hz : z ∈ Strip t₀ t₁) (u : ℝ × X) :
      |fderivWithin ℝ (fun z => ‖F z‖ ^ 2) (Strip t₀ t₁) z u| ≤
        2 * ‖F z‖ * ‖fderivWithin ℝ F (Strip t₀ t₁) z u‖ := by
    rw [(hd z hz).hasFDerivWithinAt.norm_sq.fderivWithin (hu z hz)]
    change |(2:ℕ) • inner ℝ (F z) (fderivWithin ℝ F (Strip t₀ t₁) z u)| ≤ _
    rw [nsmul_eq_mul,abs_mul,Nat.cast_ofNat,abs_of_pos (two_pos : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
  refine ⟨fun z _ => norm_nonneg _,hF.norm_sq ℝ,fun z hz => hs z hz _,fun z hz v => ?_⟩
  have hv : ‖fderivWithin ℝ F (Strip t₀ t₁) z ((0,v) : ℝ × X)‖ ≤
      ‖v‖ * ‖classicalGradient (fun y => F (z.1,y)) z.2‖ := by
    have hn : ‖classicalGradient (fun y => F (z.1,y)) z.2‖ =
        √(∑ i, ‖fderiv ℝ (fun y => F (z.1,y)) z.2 (axis i)‖ ^ 2) := PiLp.norm_eq_of_L2 _
    rw [hn,(strip_spatial hd hz).fderiv]
    exact plane_linear ((fderivWithin ℝ F (Strip t₀ t₁) z).comp
      (ContinuousLinearMap.inr ℝ ℝ X)).toLinearMap v
  refine (hs z hz _).trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_)
  ring

/-- The sixth norm on a closed strip for maps into a real inner product space. The time derivative
is one-sided at the two ends. -/
theorem strip_array (hlt : t₀ < t₁) (hF : ContDiffOn ℝ 1 F (Strip t₀ t₁))
    (h₂ : eLpNorm F 2 μ₀ < ⊤) :
    eLpNorm F 6 μ₀ ≤ eLpNorm (fun y => F (t₀,y)) 4 volume +
      4 * (eLpNorm (fun z => fderivWithin ℝ F (Strip t₀ t₁) z ((1,0) : ℝ × X)) 2 μ₀ +
        eLpNorm (fun z => classicalGradient (fun y => F (z.1,y)) z.2) 2 μ₀) := by
  have h := (array_strip hlt hF).six hlt (by rwa [eLpNorm_norm])
  simpa only [eLpNorm_norm] using h

end Array

/-- Lemma `st:short-null:euclidean` for real and complex functions. -/
theorem strip_scalar {𝕜 : Type*} [RCLike 𝕜] (hlt : t₀ < t₁) {F : ℝ × X → 𝕜}
    (hF : ContDiffOn ℝ 1 F (Strip t₀ t₁)) (h₂ : eLpNorm F 2 μ₀ < ⊤) :
    eLpNorm F 6 μ₀ ≤ eLpNorm (fun y => F (t₀,y)) 4 volume +
      4 * (eLpNorm (fun z => fderivWithin ℝ F (Strip t₀ t₁) z ((1,0) : ℝ × X)) 2 μ₀ +
        eLpNorm (fun z => classicalGradient (fun y => F (z.1,y)) z.2) 2 μ₀) :=
  strip_array hlt hF h₂

section Bundle
variable {𝕜 E H N : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ E H} {V : N → Type*} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace 𝕜 (V x)] (C : Compatible 𝕜 J V) {U : ∀ x, V x} {Φ : ℝ × X → N}

local notation "𝓒" => 𝓘(ℝ,ℝ × X)

/-- A section of a metric bundle along a `C¹` map of the closed strip into the base. The
derivatives are covariant derivatives in the images of the coordinate directions. -/
theorem bundle_strip (hlt : t₀ < t₁) (hΦ : ContMDiffOn 𝓒 J 1 Φ (Strip t₀ t₁))
    (hU : ∀ z ∈ Strip t₀ t₁, C.Smooth U (Φ z)) :
    StripMagnitude t₀ t₁ (fun z => ‖U (Φ z)‖)
      (fun z => ‖C.D U (Φ z) (mfderivWithin 𝓒 J Φ (Strip t₀ t₁) z ((1,0) : ℝ × X))‖)
      (fun z => √(∑ i, ‖C.D U (Φ z)
        (mfderivWithin 𝓒 J Φ (Strip t₀ t₁) z ((0,axis i) : ℝ × X))‖ ^ 2)) := by
  have hu : UniqueDiffOn ℝ (Strip t₀ t₁) := (uniqueDiffOn_Icc hlt).prod uniqueDiffOn_univ
  have hs (z) (hz : z ∈ Strip t₀ t₁) (u : ℝ × X) :
      |fderivWithin ℝ (fun z => ‖U (Φ z)‖ ^ 2) (Strip t₀ t₁) z u| ≤
        2 * ‖U (Φ z)‖ * ‖C.D U (Φ z) (mfderivWithin 𝓒 J Φ (Strip t₀ t₁) z u)‖ := by
    have hq := AngularCutoff.Metric.square C (hU z hz)
    have hc := mfderiv_comp_mfderivWithin z (hq.1.mdifferentiableAt (by simp))
      ((hΦ z hz).mdifferentiableWithinAt one_ne_zero) (hu z hz).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at hc
    have hv : fderivWithin ℝ (fun z => ‖U (Φ z)‖ ^ 2) (Strip t₀ t₁) z u =
        2 * RCLike.re (inner 𝕜 (C.D U (Φ z) (mfderivWithin 𝓒 J Φ (Strip t₀ t₁) z u)) (U (Φ z))) :=
      (DFunLike.congr_fun hc u).trans (hq.2 _)
    rw [hv,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2),mul_assoc]
    refine mul_le_mul_of_nonneg_left ((RCLike.abs_re_le_norm _).trans ?_) two_pos.le
    exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  refine ⟨fun z _ => norm_nonneg _,fun z hz => ?_,fun z hz => hs z hz _,fun z hz v => ?_⟩
  · exact contMDiffWithinAt_iff_contDiffWithinAt.mp
      (((AngularCutoff.Metric.square C (hU z hz)).1.of_le (by simp)).comp_contMDiffWithinAt z
        (hΦ z hz))
  · letI : NormedSpace ℝ (V (Φ z)) := NormedSpace.restrictScalars ℝ 𝕜 (V (Φ z))
    let P : X →ₗ[ℝ] TangentSpace J (Φ z) :=
      ((mfderivWithin 𝓒 J Φ (Strip t₀ t₁) z).comp (ContinuousLinearMap.inr ℝ ℝ X)).toLinearMap
    let L : X →ₗ[ℝ] V (Φ z) := {
      toFun x := C.D U (Φ z) (P x)
      map_add' x y := by
        have h := C.direction (hU z hz) 1 1 (P x) (P y)
        rw [one_smul,one_smul,RCLike.ofReal_one,one_smul,one_smul] at h
        rw [map_add,h]
      map_smul' r x := by
        have h := C.direction (hU z hz) r 0 (P x) 0
        rw [smul_zero,add_zero,RCLike.ofReal_zero,zero_smul,add_zero] at h
        rw [map_smul,h]
        exact (RCLike.real_smul_eq_coe_smul (K := 𝕜) r _).symm }
    refine (hs z hz _).trans ((mul_le_mul_of_nonneg_left (plane_linear L v)
      (by positivity)).trans_eq ?_)
    change 2 * ‖U (Φ z)‖ * (‖v‖ * √(∑ i, ‖C.D U (Φ z)
      (mfderivWithin 𝓒 J Φ (Strip t₀ t₁) z ((0,axis i) : ℝ × X))‖ ^ 2)) = _
    ring

end Bundle

section Boundary
variable {𝕜 : Type*} [RCLike 𝕜] [hlt : Fact (t₀ < t₁)] {V : Icc t₀ t₁ × X → Type*}
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]

local notation "𝓑" => ModelWithCorners.prod (𝓡∂ 1) 𝓘(ℝ,X)

/-- The unit time vector and a spatial vector on the closed strip as a manifold with boundary. -/
def timeVector (p : Icc t₀ t₁ × X) : TangentSpace 𝓑 p :=
  ((1 : TangentSpace (𝓡∂ 1) p.1),(0 : X))

@[inherit_doc timeVector]
def spaceVector (p : Icc t₀ t₁ × X) (v : X) : TangentSpace 𝓑 p :=
  ((0 : TangentSpace (𝓡∂ 1) p.1),v)

/-- The retraction of the coordinate space onto the closed strip. -/
def stripMap (z : ℝ × X) : Icc t₀ t₁ × X := (projIcc t₀ t₁ hlt.out.le z.1,z.2)

theorem stripMap_smooth : ContMDiffOn 𝓘(ℝ,ℝ × X) 𝓑 1 (stripMap (t₀ := t₀) (t₁ := t₁))
    (Strip t₀ t₁) :=
  (contMDiffOn_projIcc.comp contDiff_fst.contMDiff.contMDiffOn fun _ hz => hz.1).prodMk
    contDiff_snd.contMDiff.contMDiffOn

theorem stripMap_deriv {z : ℝ × X} (hz : z ∈ Strip t₀ t₁) :
    mfderivWithin 𝓘(ℝ,ℝ × X) 𝓑 (stripMap (t₀ := t₀) (t₁ := t₁)) (Strip t₀ t₁) z
        ((1,0) : ℝ × X) = timeVector (stripMap z) ∧
      ∀ v : X, mfderivWithin 𝓘(ℝ,ℝ × X) 𝓑 (stripMap (t₀ := t₀) (t₁ := t₁)) (Strip t₀ t₁) z
        ((0,v) : ℝ × X) = spaceVector (stripMap z) v := by
  have hu : UniqueDiffOn ℝ (Strip t₀ t₁) := (uniqueDiffOn_Icc hlt.out).prod uniqueDiffOn_univ
  have h₁ : HasMFDerivWithinAt 𝓘(ℝ,ℝ × X) (𝓡∂ 1) (fun z => projIcc t₀ t₁ hlt.out.le z.1)
      (Strip t₀ t₁) z ((mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 1) (projIcc t₀ t₁ hlt.out.le)
        (Icc t₀ t₁) z.1).comp (ContinuousLinearMap.fst ℝ ℝ X)) :=
    HasMFDerivWithinAt.comp z ((contMDiffOn_projIcc (n := 1) z.1
      hz.1).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
      (hasFDerivAt_fst.hasFDerivWithinAt.hasMFDerivWithinAt) fun _ h => h.1
  have h₂ : HasMFDerivWithinAt 𝓘(ℝ,ℝ × X) 𝓘(ℝ,X) (fun z : ℝ × X => z.2) (Strip t₀ t₁) z
      (ContinuousLinearMap.snd ℝ ℝ X) := hasFDerivAt_snd.hasFDerivWithinAt.hasMFDerivWithinAt
  have h := (h₁.prodMk h₂).mfderivWithin (hu z hz).uniqueMDiffWithinAt
  constructor
  · refine (DFunLike.congr_fun h _).trans (Prod.ext ?_ rfl)
    exact mfderivWithin_projIcc_one hz.1
  · intro v
    refine (DFunLike.congr_fun h _).trans (Prod.ext ?_ rfl)
    exact map_zero (mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 1) (projIcc t₀ t₁ hlt.out.le) (Icc t₀ t₁) z.1)

/-- Lebesgue measure on the closed strip. -/
def stripVolume (t₀ t₁ : ℝ) : Measure (Icc t₀ t₁ × X) :=
  Measure.comap (Prod.map Subtype.val id) volume

/-- Norms on the closed strip as a manifold with boundary and in the coordinate space. -/
theorem stripMap_norm {G : Type*} [NormedAddCommGroup G] (W : Icc t₀ t₁ × X → G) (p : ℝ≥0∞) :
    eLpNorm (fun z => W (stripMap z)) p μ₀ = eLpNorm W p (stripVolume t₀ t₁) := by
  have he : MeasurableEmbedding (Prod.map ((↑) : Icc t₀ t₁ → ℝ) (id : X → X)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  have hr : range (Prod.map ((↑) : Icc t₀ t₁ → ℝ) (id : X → X)) = Strip t₀ t₁ := by
    rw [range_prodMap,Subtype.range_coe,range_id]
    rfl
  rw [← hr,← he.map_comap,he.eLpNorm_map_measure]
  have hW : (fun z => W (stripMap z)) ∘ Prod.map ((↑) : Icc t₀ t₁ → ℝ) (id : X → X) = W :=
    funext fun q => congrArg W (Prod.ext (projIcc_val hlt.out.le q.1) rfl)
  rw [hW]
  rfl

/-- Lemma `st:short-null:euclidean` for a smooth section of a real or Hermitian metric bundle with
metric connection over the closed strip, as a manifold with boundary. -/
theorem strip_bundle (C : Compatible 𝕜 𝓑 V) {U : ∀ p, V p} (hU : ∀ p, C.Smooth U p)
    (h₂ : eLpNorm (fun p => ‖U p‖) 2 (stripVolume t₀ t₁) < ⊤) :
    eLpNorm (fun p => ‖U p‖) 6 (stripVolume t₀ t₁) ≤
      eLpNorm (fun y : X => ‖U (⟨t₀,left_mem_Icc.mpr hlt.out.le⟩,y)‖) 4 volume +
        4 * (eLpNorm (fun p => ‖C.D U p (timeVector p)‖) 2 (stripVolume t₀ t₁) +
          eLpNorm (fun p => √(∑ i, ‖C.D U p (spaceVector p (axis i))‖ ^ 2)) 2
            (stripVolume t₀ t₁)) := by
  have h := bundle_strip C hlt.out stripMap_smooth (fun z _ => hU (stripMap z))
  have hk := h.six hlt.out (by rwa [stripMap_norm fun p => ‖U p‖])
  have ht : eLpNorm (fun z => ‖C.D U (stripMap z) (mfderivWithin 𝓘(ℝ,ℝ × X) 𝓑 stripMap
      (Strip t₀ t₁) z ((1,0) : ℝ × X))‖) 2 μ₀ =
      eLpNorm (fun p => ‖C.D U p (timeVector p)‖) 2 (stripVolume t₀ t₁) := by
    rw [← stripMap_norm fun p => ‖C.D U p (timeVector p)‖]
    refine eLpNorm_congr_ae (StripMagnitude.strip_ae.mono fun z hz => ?_)
    exact congrArg (fun v => ‖C.D U (stripMap z) v‖) (stripMap_deriv hz).1
  have hs : eLpNorm (fun z => √(∑ i, ‖C.D U (stripMap z) (mfderivWithin 𝓘(ℝ,ℝ × X) 𝓑 stripMap
      (Strip t₀ t₁) z ((0,axis i) : ℝ × X))‖ ^ 2)) 2 μ₀ =
      eLpNorm (fun p => √(∑ i, ‖C.D U p (spaceVector p (axis i))‖ ^ 2)) 2 (stripVolume t₀ t₁) := by
    rw [← stripMap_norm fun p => √(∑ i, ‖C.D U p (spaceVector p (axis i))‖ ^ 2)]
    refine eLpNorm_congr_ae (StripMagnitude.strip_ae.mono fun z hz => ?_)
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
      congrArg (fun v => ‖C.D U (stripMap z) v‖ ^ 2) ((stripMap_deriv hz).2 _))
  rw [stripMap_norm fun p => ‖U p‖,ht,hs] at hk
  refine hk.trans_eq (congrArg (· + _) (congrArg (fun f => eLpNorm f 4 volume)
    (funext fun y => ?_)))
  have hp : stripMap ((t₀,y) : ℝ × X) = (⟨t₀,left_mem_Icc.mpr hlt.out.le⟩,y) :=
    Prod.ext (projIcc_left hlt.out.le) rfl
  rw [hp]

end Boundary
end Curvature.Optical.ShortNull
