import Curvature.Strategy.Provisional.Frame.Fields
import Curvature.Strategy.Provisional.Ordinary.FaceNorms
import Curvature.Strategy.Provisional.SurfaceArea

/-!
# Coordinate energies of a graph face

For Lemmas `st:fd152-2:frame` and `st:fd152-2:sharp`. On a graph face
`dt dy = (n√det γ_g)⁻¹ dν ≤ 2D dν`, where the bulk measure is `dν = n dt dA_t`. So the coordinate
norms of a screen field cost at most `√(2D)` times the physical norms, with
`|D_tF| = n|∇^P_LF| ≤ |∇^P_LF|`. The norms on the cap are unchanged, and the ray norm of the chart
is at most the ray norm of the face.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum nablaL nablaP)
open Optical
open Optical.NormalData (Event Sign)
open Sharp.Frame (SlabField)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

local notation "𝓧" => ClosedData.cylinder 0 S R₂

/-! ### Fields which agree on the strip -/

theorem strip_ae (S : ℝ) : ∀ᵐ z ∂Sharp.slab S, z ∈ ClosedData.cylinder 0 S R₂ := by
  have h : Sharp.slab S = volume.restrict (Icc 0 S ×ˢ (univ : Set R₂)) := by
    rw [Sharp.slab,Sharp.time,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  rw [h]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod .univ)] with z hz using hz

section Congruence

variable {K : ℝ} (A : BroadFace.Chart S K Space Space) {r q : ℕ} {F G : SlabField r q}

theorem chart_length_smul (a : ℝ) (F : SlabField r q) (z : ℝ × R₂) :
    A.length (fun z => a • F z) z = |a| * A.length F z := by
  have h (i j) : (A.P z.1).riemannian.flat z.2 (Bootstrap.Root.frame (A.P z.1) z.2 i)
      (Bootstrap.Root.frame (A.P z.1) z.2 j) = if i = j then 1 else 0 :=
    Bootstrap.Root.ortho (A.P z.1) z.2 i j
  exact (Tensor.metricNorm_properties h (F z) 0 a).2.2

theorem chart_length_congr {z : ℝ × R₂} (h : F z = G z) : A.length F z = A.length G z := by
  rw [BroadFace.Chart.length,BroadFace.Chart.length,h]

theorem chart_gradient_congr (h : EqOn F G 𝓧) {z : ℝ × R₂} (hz : z ∈ 𝓧) :
    A.gradient F z = A.gradient G z := by
  have he : (fun y => F (z.1,y)) = fun y => G (z.1,y) :=
    funext fun y => h (show (z.1,y) ∈ 𝓧 from ⟨hz.1,mem_univ _⟩)
  rw [BroadFace.Chart.gradient,BroadFace.Chart.gradient,he]

theorem chart_time_congr (h : EqOn F G 𝓧) {z : ℝ × R₂} (hz : z ∈ 𝓧) : A.Dt F z = A.Dt G z := by
  change SectionCurl.Dt (Icc 0 S) A.A F z = SectionCurl.Dt (Icc 0 S) A.A G z
  have hd (I : (Fin r → Fin 2)) (J : Fin q → Fin 2) :
      derivWithin (fun t => Tensor.components Sharp.Frame.basis r q (F (t,z.2)) (I,J)) (Icc 0 S)
        z.1 = derivWithin (fun t => Tensor.components Sharp.Frame.basis r q (G (t,z.2)) (I,J))
          (Icc 0 S) z.1 :=
    derivWithin_congr (fun t ht => by rw [h (show (t,z.2) ∈ 𝓧 from ⟨ht,mem_univ _⟩)])
      (by rw [h (show (z.1,z.2) ∈ 𝓧 from hz)])
  simp only [SectionCurl.Dt,h hz,hd]

theorem chart_bulk_congr {r' q' : ℕ} {F : SlabField r q} {G : SlabField r' q'}
    (h : ∀ z ∈ 𝓧, A.length F z = A.length G z) : A.bulk F = A.bulk G :=
  eLpNorm_congr_ae ((strip_ae S).mono h)

theorem chart_energy_congr (h : EqOn F G 𝓧) : A.E₁ F = A.E₁ G := by
  rw [BroadFace.Chart.E₁,BroadFace.Chart.E₁,
    chart_bulk_congr A fun z hz => chart_length_congr A (chart_time_congr A h hz),
    chart_bulk_congr A fun z hz => chart_length_congr A (chart_gradient_congr A h hz),
    chart_bulk_congr A fun z hz => chart_length_congr A (h hz)]

theorem chart_ordinary_congr (h : EqOn F G 𝓧) : A.ordinary F = A.ordinary G := by
  have hc (p : ℝ≥0∞) : A.cap F p = A.cap G p := by
    rw [BroadFace.Chart.cap,BroadFace.Chart.cap]
    exact congrArg (fun f : R₂ → ℝ => eLpNorm f p (A.area 0)) (funext fun y =>
      chart_length_congr A (h (show ((0:ℝ),y) ∈ 𝓧 from A.initial y)))
  rw [BroadFace.Chart.ordinary,BroadFace.Chart.ordinary,chart_energy_congr A h,hc,hc]

theorem chart_rays_congr (h : EqOn F G 𝓧) : A.Q F = A.Q G := by
  have he (y : R₂) : eLpNorm (fun t => A.length F (t,y)) 2 (Sharp.time S) =
      eLpNorm (fun t => A.length G (t,y)) 2 (Sharp.time S) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact chart_length_congr A (h (show (t,y) ∈ 𝓧 from ⟨ht,mem_univ _⟩))
  exact congrArg (fun f : R₂ → ℝ≥0∞ => eLpNorm f ⊤ volume) (funext he)

end Congruence

/-! ### The measures -/

namespace FaceChart

variable {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ)

/-- The density of the induced area lies between `D⁻¹` and D. -/
theorem density_comparison (hC : C.Comparison D) (hD : 1 ≤ D) {t : ℝ} (ht : t ∈ Icc 0 S)
    (q : FaceLabels) : D⁻¹ ≤ C.density (t,q) ∧ C.density (t,q) ≤ D := by
  let I := ContinuousLinearMap.inr ℝ ℝ R₂
  refine plane_density_bounds (EuclideanSpace.basisFun (Fin 2) ℝ)
    (F := (C.metric (t,q)).bilinearComp I I) (fun v w => C.metric_symm ht q _ _) hD fun v => ?_
  have k := hC t ht q (0,v)
  simp only [zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add] at k
  exact k

/-- The labels on a face are determined by the points. -/
theorem face_injective (c : ℝ) : InjOn (C.face c) (Icc 0 S ×ˢ univ) := by
  rintro ⟨t,y⟩ hy ⟨r,w⟩ hw he
  have h₀ : t = r := congrArg Prod.fst he
  subst h₀
  have h₁ : C.X (t,(c,y)) = C.X (t,(c,w)) := congrArg Prod.snd he
  have h₂ := (C.slices.right t hy.1 (c,y)).symm.trans
    ((congrArg (fun x => C.inverse (t,x)) h₁).trans (C.slices.right t hy.1 (c,w)))
  exact congrArg (Prod.mk t) (congrArg Prod.snd h₂)

/-- Lebesgue measure in the labels is at most 2D times the bulk measure. -/
theorem strip_le (hC : C.Comparison D) (hD : 1 ≤ D)
    (hn : ∀ p : Event, p.1 ∈ Icc 0 S → 1/2 ≤ T.slab.n p) (c : ℝ) : stripMeasure S ≤
      ENNReal.ofReal (2*D) • (stripMeasure S).withDensity
        fun p => ENNReal.ofReal (C.bulkDensity c p) := by
  have h₀ : 0 < D := zero_lt_one.trans_le hD
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← withDensity_one (μ := stripMeasure S)]
  refine withDensity_mono ?_
  rw [stripMeasure_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod .univ)] with p hp
  have h₁ := (C.density_comparison hC hD hp.1 (c,p.2)).1
  have h₂ := hn (C.face c p) hp.1
  change 1 ≤ ENNReal.ofReal (2*D) * ENNReal.ofReal (C.bulkDensity c p)
  rw [← ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal]
  calc (1:ℝ) = 2*D*(1/2*D⁻¹) := by field_simp
    _ ≤ 2*D*C.bulkDensity c p := mul_le_mul_of_nonneg_left
      (mul_le_mul h₂ h₁ (inv_pos.mpr h₀).le (by linarith)) (by positivity)

/-- The bulk norm of a magnitude on a face in the labels. -/
theorem eLpNorm_faceMeasure (c : ℝ) (m : Event → ℝ) (q : ℝ≥0∞) :
    eLpNorm m q (faceMeasure T σ θ c S) = eLpNorm (fun z => m (C.face c z)) q
      ((stripMeasure S).withDensity fun p => ENNReal.ofReal (C.bulkDensity c p)) := by
  rw [C.faceMeasure_map le_rfl c]
  refine eLpNorm_map_injOn (measurableSet_Icc.prod .univ) ?_ (C.face_continuousOn c)
    (C.face_injective c) m q
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [stripMeasure_eq]
  exact ae_restrict_mem (measurableSet_Icc.prod .univ)

/-- The square norm in the labels costs at most `√(2D)` times the bulk norm. -/
theorem eLpNorm_strip_le (hC : C.Comparison D) (hD : 1 ≤ D)
    (hn : ∀ p : Event, p.1 ∈ Icc 0 S → 1/2 ≤ T.slab.n p) (c : ℝ) (m : Event → ℝ) :
    eLpNorm (fun z => m (C.face c z)) 2 (stripMeasure S) ≤
      ENNReal.ofReal √(2*D) * eLpNorm m 2 (faceMeasure T σ θ c S) := by
  have h₀ : 0 < 2*D := by linarith
  refine (eLpNorm_mono_measure _ (C.strip_le hC hD hn c)).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top,C.eLpNorm_faceMeasure c m 2,smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos h₀,Real.sqrt_eq_rpow]
  simp

/-- The norm on the initial section in the labels. -/
theorem eLpNorm_faceArea (c : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S) (m : Space → ℝ) (q : ℝ≥0∞) :
    eLpNorm m q (faceArea T σ θ c t) = eLpNorm (fun y : R₂ => m (C.X (t,(c,y)))) q
      (volume.withDensity fun y : R₂ => ENNReal.ofReal (C.density (t,(c,y)))) := by
  rw [C.section_area ht c]
  refine eLpNorm_map_injOn .univ (.of_forall fun _ => mem_univ _) (Continuous.continuousOn ?_)
    (fun y _ w _ he => ?_) m q
  · exact continuousOn_univ.mp ((continuous_snd.comp_continuousOn (C.face_continuousOn c)).comp
      (Continuous.prodMk_right t).continuousOn fun _ _ => ⟨ht,mem_univ _⟩)
  · exact congrArg Prod.snd (C.face_injective c (x₁ := (t,y)) (x₂ := (t,w)) ⟨ht,mem_univ _⟩
      ⟨ht,mem_univ _⟩ (congrArg (Prod.mk t) he))

end FaceChart

/-! ### The norms of a screen field -/

namespace PrefixLabels

variable (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ) {k : ℕ}
  {K : ℝ} (hD : D ≤ K) (hK : 2 ≤ K)

theorem chartOf_bulk (F : SlotField k) :
    (L.chartOf H σ θ c hD hK).bulk ((L.graphChart σ θ).planeField c F) ≤
      ENNReal.ofReal √(2*D) * bulkNorm T σ θ c S 2 F := by
  refine Eq.trans_le ?_ ((L.graphChart σ θ).eLpNorm_strip_le (H.graph σ θ) H.one
    (fun p hp => (h.lapse p.1 hp p.2).1) c (fieldLength T σ θ F))
  exact eLpNorm_congr_ae ((strip_ae S).mono fun z hz =>
    L.length_chart H σ θ c (L.chartOf H σ θ c hD hK) (fun _ _ => rfl) F hz)

theorem chartOf_area : (L.chartOf H σ θ c hD hK).area 0 = volume.withDensity fun y : R₂ =>
    ENNReal.ofReal ((L.graphChart σ θ).density (0,(c,y))) := by
  rw [BroadFace.Chart.area_eq]
  refine congrArg _ (funext fun y => congrArg ENNReal.ofReal ?_)
  have h₁ : ((L.chartOf H σ θ c hD hK).P 0).matrix y =
      ((L.branch H σ θ).P₀ c).matrix y := by
    refine Matrix.ext fun i j => ?_
    exact congrArg (fun g : R₂ →L[ℝ] R₂ →L[ℝ] ℝ => g (Sobolev.axis i) (Sobolev.axis j))
      ((L.chartOf H σ θ c hD hK).P_g (zero_time T) y)
  change √(((L.chartOf H σ θ c hD hK).P 0).matrix y).det = _
  rw [h₁,L.branch_plane]
  rfl

theorem chartOf_cap (F : SlotField k) (p : ℝ≥0∞) :
    (L.chartOf H σ θ c hD hK).cap ((L.graphChart σ θ).planeField c F) p = capNorm T σ θ c p F := by
  rw [BroadFace.Chart.cap,L.chartOf_area H σ θ c hD hK]
  refine Eq.trans ?_ ((L.graphChart σ θ).eLpNorm_faceArea c (zero_time T)
    (fun x => fieldLength T σ θ F (0,x)) p).symm
  exact congrArg (fun f : R₂ → ℝ => eLpNorm f p _) (funext fun y =>
    L.length_chart H σ θ c (L.chartOf H σ θ c hD hK) (fun _ _ => rfl) F
    (z := (0,y)) ⟨zero_time T,mem_univ _⟩)

theorem chartOf_rays (F : SlotField k) :
    (L.chartOf H σ θ c hD hK).Q ((L.graphChart σ θ).planeField c F) ≤ rayNorm T σ θ c S F := by
  rw [(L.graphChart σ θ).rayNorm_eq h c le_rfl F,BroadFace.Chart.Q,Sharp.Q,Sharp.xt,
    eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun y => ?_)
  rw [enorm_eq_self]
  refine Eq.trans_le (eLpNorm_congr_ae ?_) (le_iSup (fun y : R₂ => eLpNorm (fun t =>
    (T.phase σ).size (t,(L.graphChart σ θ).X (t,(c,y))) θ (F (t,(L.graphChart σ θ).X (t,(c,y)))))
      2 (volume.restrict (Icc 0 S))) y)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact L.length_chart H σ θ c (L.chartOf H σ θ c hD hK) (fun _ _ => rfl) F (z := (t,y))
    ⟨ht,mem_univ _⟩

variable {F : SlotField k} (hF : (T.phase σ).ScreenTensor θ F)
include hF

/-- The bulk energy of a screen field in the labels. -/
theorem chartOf_energy :
    (L.chartOf H σ θ c hD hK).E₁ ((L.graphChart σ θ).planeField c F) ≤ ENNReal.ofReal √(2*D) *
      (bulkNorm T σ θ c S 2 F + bulkNorm T σ θ c S 2 (nablaP (T.phase σ) θ F) +
        bulkNorm T σ θ c S 2 (nablaL (T.phase σ) θ F)) := by
  have h₁ : (L.chartOf H σ θ c hD hK).bulk ((L.chartOf H σ θ c hD hK).Dt
      ((L.graphChart σ θ).planeField c F)) ≤
        (L.chartOf H σ θ c hD hK).bulk ((L.graphChart σ θ).planeField c
          (nablaL (T.phase σ) θ F)) := by
    refine eLpNorm_mono_ae ((strip_ae S).mono fun z hz => ?_)
    have hn := h.lapse z.1 hz.1 ((L.graphChart σ θ).X (z.1,(c,z.2)))
    have he : (L.chartOf H σ θ c hD hK).Dt ((L.graphChart σ θ).planeField c F) z =
        T.slab.n ((L.graphChart σ θ).face c z) • (L.graphChart σ θ).planeField c
          (nablaL (T.phase σ) θ F) z := L.time_setting H σ θ c hF hz
    rw [chart_length_congr _ (G := fun z' => T.slab.n ((L.graphChart σ θ).face c z) •
      (L.graphChart σ θ).planeField c (nablaL (T.phase σ) θ F) z') he,chart_length_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_abs]
    refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨?_,hn.2⟩)
    exact (by norm_num : (-1:ℝ) ≤ 1/2).trans hn.1
  have h₂ : (L.chartOf H σ θ c hD hK).bulk ((L.chartOf H σ θ c hD hK).gradient
      ((L.graphChart σ θ).planeField c F)) = (L.chartOf H σ θ c hD hK).bulk
        ((L.graphChart σ θ).planeField c (nablaP (T.phase σ) θ F)) :=
    chart_bulk_congr _ fun z hz => chart_length_congr _
      (L.gradient_chart H σ θ c (L.chartOf H σ θ c hD hK) (fun _ _ => rfl) hF hz)
  rw [BroadFace.Chart.E₁,h₂]
  refine (add_le_add (add_le_add (h₁.trans (L.chartOf_bulk H σ θ c hD hK _))
    (L.chartOf_bulk H σ θ c hD hK _)) (L.chartOf_bulk H σ θ c hD hK _)).trans_eq ?_
  ring

/-- The complete first energy of a screen field in the labels. -/
theorem chartOf_ordinary :
    (L.chartOf H σ θ c hD hK).ordinary ((L.graphChart σ θ).planeField c F) ≤
      ENNReal.ofReal √(2*D) * faceEnergy T σ θ c S F := by
  have h₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal √(2*D) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_sqrt.mpr (by linarith [H.one]))
  rw [BroadFace.Chart.ordinary,L.chartOf_cap,L.chartOf_cap,faceEnergy,mul_add,mul_add]
  exact add_le_add (add_le_add (L.chartOf_energy H σ θ c hD hK hF)
    (le_mul_of_one_le_left zero_le h₁)) (le_mul_of_one_le_left zero_le h₁)

end PrefixLabels
end Curvature.Strategy.Provisional
