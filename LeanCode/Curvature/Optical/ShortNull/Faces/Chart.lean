import Curvature.Atoms.WeakRegular
import Curvature.Optical.ShortNull.Corestrict
import Curvature.Optical.ShortNull.Sobolev.SlabSix

/-!
# Null faces in the chart of a short null slab

A null face with its own parameter manifold and a short null slab with the same image are compared
for the traces of `st:fd149-2:predicates`. The transition from the closed strip to the parameters
is smooth up to both caps. It carries the coordinate directions to the generator, times the lapse,
and to a basis of the sections. Hence the generator, its scalar derivative and the section gradient
of a face test are the ones of the transported chart.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary Observer
open Heat.Plane (X)
open Optical.ShortNull (Slab Strip left_inverse)

local notation "A" => 𝓡∂ 3
local notation "𝓒" => 𝓘(ℝ,ℝ × X)

variable {E H M Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [TopologicalSpace Q]
    [ChartedSpace (EuclideanHalfSpace 3) Q] [IsManifold (𝓡∂ 3) ∞ Q]
    {g : BilinearField I M} {t : M → ℝ} {a b C : ℝ} {j : Q → M}
    (h : NullFace I g t a b j)

include h in
/-- A map into the parameters of a null face is smooth when its composition with the embedding is,
also at the points of the caps. -/
theorem corestrict {L B Y : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace B]
    [TopologicalSpace Y] [ChartedSpace B Y] {U : ModelWithCorners ℝ L B} {f : Y → Q} {s : Set Y}
    {y : Y} (hf : ContMDiffWithinAt U I ∞ (j ∘ f) s y) : ContMDiffWithinAt U A ∞ f s y := by
  haveI : IsManifold A 1 Q := .of_le (n := ∞) (by simp)
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let q := f y
  obtain ⟨G,V,hG⟩ := h.extensions q q (j q) (mem_extChartAt_source q) (mem_extChartAt_source (j q))
  let φ := extChartAt A q
  have hd (v : TangentSpace A q) : fderiv ℝ G (φ q) (chartD A q q v) =
      chartD I (j q) (j q) (mfderiv A I j q v) :=
    hG.deriv (mem_extChartAt_source q) hG.mem (h.smooth.mdifferentiable (by simp) q) v
  have hi' : Function.Injective (fderiv ℝ G (φ q)) := by
    obtain ⟨L,hL⟩ := chartD_invertible A (mem_extChartAt_source (I := A) q)
    have h₁ (u : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ G (φ q) u =
        chartD I (j q) (j q) (mfderiv A I j q (L.symm u)) := by
      rw [← hd,← hL]
      exact congrArg (fderiv ℝ G (φ q)) (L.apply_symm_apply u).symm
    intro u v huv
    exact L.symm.injective (h.immersion q ((chartD_invertible I
      (mem_extChartAt_source (I := I) (j q))).injective ((h₁ u).symm.trans (huv.trans (h₁ v)))))
  have hi : Function.Injective
      (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,E) G (φ q)) := by
    rw [mfderiv_eq_fderiv]
    exact hi'
  have hg : ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,E) ∞ G (φ q) :=
    (hG.smooth.contDiffAt (hG.isOpen.mem_nhds hG.mem)).contMDiffAt
  obtain ⟨r,hr,he⟩ := left_inverse hg hi
  have hc : ContinuousWithinAt f s y := h.embedding.continuousWithinAt_iff.mpr hf.continuousWithinAt
  have ha := (contMDiffWithinAt_iff_target.mp hf).2
  have hφ : ContinuousWithinAt (φ ∘ f) s y :=
    ContinuousAt.comp_continuousWithinAt (f := f) (continuousAt_extChartAt q) hc
  have h₀ : G (φ q) = extChartAt I (j q) (j q) := hG.agrees q (mem_extChartAt_source q) hG.mem
  rw [h₀] at hr
  rw [contMDiffWithinAt_iff_target]
  have hs := hr.comp_contMDiffWithinAt (f := extChartAt I (j q) ∘ j ∘ f) y ha
  refine ⟨hc,hs.congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := A) q),
      hφ.eventually (hG.isOpen.mem_nhds hG.mem),hφ.eventually he] with x h₁ h₂ h₃
    change φ (f x) = r (extChartAt I (j q) (j (f x)))
    rw [← hG.agrees (f x) h₁ h₂]
    exact h₃.symm
  · change φ q = r (extChartAt I (j q) (j q))
    rw [← h₀]
    exact he.self_of_nhds.symm

variable (T : Slab I g t a b C) (hr : range j = T.carrier)

include h hr in
theorem exists_parameter : ∃ κ : ℝ × X → Q, (∀ z ∈ Strip a b, j (κ z) = T.Ψ z) ∧
    ContMDiffOn 𝓒 A ∞ κ (Strip a b) := by
  have hm (z : ℝ × X) (hz : z ∈ Strip a b) : ∃ q, j q = T.Ψ z := hr.superset (T.mem hz)
  have hz₀ : ((a,0) : ℝ × X) ∈ Strip a b := ⟨left_mem_Icc.mpr T.lt.le,trivial⟩
  haveI : Nonempty Q := ⟨(hm _ hz₀).choose⟩
  let κ (z : ℝ × X) : Q := Function.invFun j (T.Ψ z)
  have hκ (z : ℝ × X) (hz : z ∈ Strip a b) : j (κ z) = T.Ψ z := Function.invFun_eq (hm z hz)
  exact ⟨κ,hκ,fun z hz => h.corestrict ((T.smooth z hz).congr (fun y hy => hκ y hy) (hκ z hz))⟩

/-- The parameters of the face in the coordinates of the slab. -/
def parameter : ℝ × X → Q := (h.exists_parameter T hr).choose

variable {z : ℝ × X}

theorem parameter_val (hz : z ∈ Strip a b) : j (h.parameter T hr z) = T.Ψ z :=
  (h.exists_parameter T hr).choose_spec.1 z hz

theorem parameter_smooth : ContMDiffOn 𝓒 A ∞ (h.parameter T hr) (Strip a b) :=
  (h.exists_parameter T hr).choose_spec.2

theorem parameter_onto (q : Q) : ∃ z ∈ Strip a b, h.parameter T hr z = q := by
  obtain ⟨z,hz,he⟩ := T.exists_chart (hr.subset (mem_range_self q))
  exact ⟨z,hz,h.embedding.injective ((h.parameter_val T hr hz).trans he)⟩

/-- The differential of the parameters, taken within the closed strip. -/
def direction (z : ℝ × X) : ℝ × X →L[ℝ] TangentSpace A (h.parameter T hr z) :=
  mfderivWithin 𝓒 A (h.parameter T hr) (Strip a b) z

theorem direction_push (hz : z ∈ Strip a b) (v : ℝ × X) :
    (mfderiv A I j (h.parameter T hr z) (h.direction T hr z v) : E) = T.push z v := by
  have hd : UniqueDiffWithinAt ℝ (Strip a b) z := T.unique z hz
  have h₁ := mfderiv_comp_mfderivWithin z (h.smooth.mdifferentiable (by simp) _)
    ((h.parameter_smooth T hr z hz).mdifferentiableWithinAt (by simp)) hd.uniqueMDiffWithinAt
  have h₂ : mfderivWithin 𝓒 I (j ∘ h.parameter T hr) (Strip a b) z =
      mfderivWithin 𝓒 I T.Ψ (Strip a b) z :=
    mfderivWithin_congr (fun y hy => h.parameter_val T hr hy) (h.parameter_val T hr hz)
  exact (DFunLike.congr_fun h₁ v).symm.trans (DFunLike.congr_fun h₂ v)

theorem direction_injective (hz : z ∈ Strip a b) : Function.Injective (h.direction T hr z) :=
  fun v w hv => T.immersion hz ((h.direction_push T hr hz v).symm.trans
    ((congrArg (fun u => (mfderiv A I j (h.parameter T hr z) u : E)) hv).trans
      (h.direction_push T hr hz w)))

theorem direction_surjective (hz : z ∈ Strip a b) :
    Function.Surjective (h.direction T hr z) := by
  letI := tangent_finite A (h.parameter T hr z)
  have hd : finrank ℝ (ℝ × X) = finrank ℝ (TangentSpace A (h.parameter T hr z)) := by
    rw [tangent_finrank]
    simp [X]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (h.direction T hr z).toLinearMap) hd).mp (h.direction_injective T hr hz)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem form_congr {p q : M} (he : p = q) (u v : E) :
    (g p : E →L[ℝ] E →L[ℝ] ℝ) u v = (g q : E →L[ℝ] E →L[ℝ] ℝ) u v := by
  subst he
  rfl

include T hr in
/-- The normalized generator of the face is the one of the slab. -/
theorem generator_slab (q : Q) : T.L (j q) = h.L q := by
  obtain ⟨z,hz,rfl⟩ := h.parameter_onto T hr q
  have hj : j (h.parameter T hr z) ∈ T.carrier := hr.subset (mem_range_self _)
  refine h.unique _ _ (fun v => ?_) (T.normalized hj)
  obtain ⟨w,rfl⟩ := h.direction_surjective T hr hz v
  have he := h.parameter_val T hr hz
  have h₁ : (T.L (j (h.parameter T hr z)) : E) = T.L (T.Ψ z) :=
    congrArg (fun p => (T.L p : E)) he
  refine (form_congr he _ _).trans ?_
  refine Eq.trans ?_ (T.orthogonal z hz w)
  exact congrArg₂ (fun u v : E => (g (T.Ψ z) : E →L[ℝ] E →L[ℝ] ℝ) u v) h₁
    (h.direction_push T hr hz w)

/-- The coordinate time direction is the generator times the lapse. -/
theorem direction_time (hz : z ∈ Strip a b) : h.direction T hr z ((1,0) : ℝ × X) =
    lapse I g t (T.Ψ z) • h.generator (h.parameter T hr z) := by
  have he := h.parameter_val T hr hz
  apply h.immersion
  rw [map_smul,h.d_generator,← h.generator_slab T hr]
  refine (h.direction_push T hr hz _).trans ((T.push_axis hz).trans ?_)
  exact congrArg (fun p => (lapse I g t (T.Ψ z) • T.L p : E)) he.symm

/-- The auxiliary face metric in the coordinate directions of the sections. -/
theorem direction_metric (hz : z ∈ Strip a b) (v w : X) :
    h.faceMetric (h.parameter T hr z) (h.generator _) (h.direction T hr z (0,v)) = 0 ∧
      h.faceMetric (h.parameter T hr z) (h.direction T hr z (0,v)) (h.direction T hr z (0,w)) =
        T.γ z v w := by
  have he := h.parameter_val T hr hz
  have hn : (normal I g t (j (h.parameter T hr z)) : E) = normal I g t (T.Ψ z) :=
    congrArg (fun p => (normal I g t p : E)) he
  have hp (v : X) : g (j (h.parameter T hr z)) (mfderiv A I j _ (h.direction T hr z (0,v)))
      (normal I g t (j (h.parameter T hr z))) = 0 := by
    refine (form_congr he _ _).trans (Eq.trans ?_
      ((T.ambient.metric.symm _ _ _).trans (T.lift_perp_T hz v)))
    exact congrArg₂ (fun u v : E => (g (T.Ψ z) : E →L[ℝ] E →L[ℝ] ℝ) u v)
      (h.direction_push T hr hz _) hn
  constructor
  · rw [h.faceMetric_apply,h.d_generator,h.orthogonal,hp,mul_zero,add_zero]
  · rw [h.faceMetric_apply,hp,zero_mul,add_zero]
    refine (form_congr he _ _).trans ?_
    exact congrArg₂ (fun u v : E => (g (T.Ψ z) : E →L[ℝ] E →L[ℝ] ℝ) u v)
      (h.direction_push T hr hz _) (h.direction_push T hr hz _)

/-- The face trace in an orthonormal pair of coordinate directions. -/
theorem trace_direction (hz : z ∈ Strip a b) {e : Fin 2 → X}
    (he : ∀ i k, T.γ z (e i) (e k) = if i = k then 1 else 0)
    (B : LinearMap.BilinForm ℝ (TangentSpace A (h.parameter T hr z))) :
    h.faceTrace _ B = B (h.generator _) (h.generator _) +
      ∑ i, B (h.direction T hr z (0,e i)) (h.direction T hr z (0,e i)) := by
  letI := tangent_finite A (h.parameter T hr z)
  let k := h.faceMetric (h.parameter T hr z)
  let F : Fin 3 → TangentSpace A (h.parameter T hr z) :=
    Fin.cons (h.generator _) fun i => h.direction T hr z (0,e i)
  have hu : k (h.generator _) (h.generator _) = 1 := by
    change h.faceMetric _ _ _ = 1
    rw [h.faceMetric_apply,h.d_generator,(h.nullVector _).2,h.pairing]
    norm_num
  have hF (i l : Fin 3) : k (F i) (F l) = if i = l then 1 else 0 := by
    cases i using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero => exact hu
      | succ l =>
        rw [if_neg (Fin.succ_ne_zero l).symm]
        exact (h.direction_metric T hr hz (e l) 0).1
    | succ i =>
      cases l using Fin.cases with
      | zero =>
        rw [if_neg (Fin.succ_ne_zero i)]
        exact (h.faceMetric_symm _ _ _).trans (h.direction_metric T hr hz (e i) 0).1
      | succ l =>
        refine ((h.direction_metric T hr hz (e i) (e l)).2.trans (he i l)).trans ?_
        simp only [Fin.succ_inj]
  obtain ⟨b,hbe,hb⟩ := FaceTrace.ortho_basis
    ((tangent_finrank (h.parameter T hr z)).trans (by simp)) hF
  rw [h.faceTrace_eq _ _ hb,Fin.sum_univ_succ]
  simp only [hbe]
  rfl

section Tests

variable (j) in
/-- A function on the parameters as a function on the ambient manifold. -/
def ambient (f : Q → ℝ) : M → ℝ := Function.extend j f 0

include h in
omit [IsManifold I ∞ M] [IsManifold (𝓡∂ 3) ∞ Q] in
theorem ambient_apply (f : Q → ℝ) (q : Q) : ambient j f (j q) = f q :=
  h.embedding.injective.extend_apply f 0 q

variable {f : Q → ℝ}

include h hr

theorem ambient_chart (f : Q → ℝ) (hz : z ∈ Strip a b) :
    (ambient j f ∘ T.Ψ) z = (f ∘ h.parameter T hr) z := by
  rw [Function.comp_apply,← h.parameter_val T hr hz,h.ambient_apply]
  rfl

theorem ambient_regular (hf : ContMDiff A 𝓘(ℝ,ℝ) ∞ f) : T.Regular (ambient j f) := by
  have hc : ContMDiffOn 𝓒 𝓘(ℝ,ℝ) ∞ (f ∘ h.parameter T hr) (Strip a b) :=
    hf.comp_contMDiffOn (h.parameter_smooth T hr)
  exact ((contMDiffOn_iff_contDiffOn.mp hc).of_le (by simp)).congr
    fun z hz => h.ambient_chart T hr f hz

theorem ambient_deriv (hf : ContMDiff A 𝓘(ℝ,ℝ) ∞ f) (hz : z ∈ Strip a b) (v : ℝ × X) :
    fderivWithin ℝ (ambient j f ∘ T.Ψ) (Strip a b) z v =
      mvfderiv A f (h.parameter T hr z) (h.direction T hr z v) := by
  have hd : UniqueDiffWithinAt ℝ (Strip a b) z := T.unique z hz
  rw [fderivWithin_congr (fun y hy => h.ambient_chart T hr f hy) (h.ambient_chart T hr f hz),
    ← mfderivWithin_eq_fderivWithin]
  exact DFunLike.congr_fun (mfderiv_comp_mfderivWithin z (hf.mdifferentiable (by simp) _)
    ((h.parameter_smooth T hr z hz).mdifferentiableWithinAt (by simp)) hd.uniqueMDiffWithinAt) v

/-- The derivative of a face test along the generator. -/
theorem ambient_null (hf : ContMDiff A 𝓘(ℝ,ℝ) ∞ f) (q : Q) :
    T.nullRate (ambient j f) (j q) = h.Lf f q := by
  obtain ⟨z,hz,rfl⟩ := h.parameter_onto T hr q
  have h₁ := T.time_rate hz (ambient j f)
  rw [h.ambient_deriv T hr hf hz,h.direction_time T hr hz,map_smul] at h₁
  rw [h.parameter_val T hr hz]
  exact (smul_right_injective ℝ (T.lapse_pos _).ne' h₁).symm

/-- The section gradient length of a face test. -/
theorem ambient_section (hf : ContMDiff A 𝓘(ℝ,ℝ) ∞ f) (q : Q) :
    T.sectionRate (ambient j f) (j q) = h.sectionGradient f q := by
  obtain ⟨z,hz,rfl⟩ := h.parameter_onto T hr q
  rw [h.parameter_val T hr hz]
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := (T.γ z).toBilinForm)
    (fun u v => T.ambient.metric.symm _ _ _) (fun v hv => (mul_pos (inv_pos.mpr
      (zero_lt_one.trans_le T.one_le)) (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le
        (T.γ_bounds hz v).1) (show finrank ℝ X = 2 by simp [X])
  rw [T.sectionRate_chart hz,CoordinateDensity.covectorSq_frame (T.γ_invertible hz) hb]
  let u := (mvfderiv A f (h.parameter T hr z)).toLinearMap
  have ht := h.trace_direction T hr hz (e := b) hb (u.smulRight u)
  change h.faceTrace _ (u.smulRight u) = h.Lf f _ * h.Lf f _ +
    ∑ i, u (h.direction T hr z (0,b i)) * u (h.direction T hr z (0,b i)) at ht
  change _ = √(h.faceTrace _ (u.smulRight u) - h.Lf f _ ^ 2)
  rw [ht,← sq,add_sub_cancel_left]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [Real.norm_eq_abs,sq_abs,← sq]
  exact congrArg (· ^ 2) (h.ambient_deriv T hr hf hz (0,b i))

end Tests

end Curvature.Atoms.NullFace
