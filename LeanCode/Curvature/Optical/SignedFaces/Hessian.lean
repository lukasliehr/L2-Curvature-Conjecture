import Curvature.Atoms.Sheet.CutMeasure
import Curvature.Optical.SignedFaces.Observer
import Curvature.Strategy.Framed.Maximal.Restriction
import Curvature.Strichartz.Parametrix.Hypotheses

/-!
# The frame Hessian on restricted faces

`st:fd149-2:hessian`. The pointwise estimate of the entries `e_i(e_k u_σ)` by the second form, the
gradient of the null lapse and the connection coefficients of the slices is integrated over the
sections and over the time windows of a face. On a positive-length window the framed slab and the
restricted phase satisfy `(Ht)` and `(H4)` with the same number.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped Curvature.NormalFoliation ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.SignedFaces

open Angular (Space Sphere)
open Lapse (UniformProduct)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Strategy (Sign)
open Strichartz (Gamma frameD frameH)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ : ℝ} {D : UniformProduct S Λ}

/-- The length of the connection coefficients `Γ^l_{ik}` of the slices in the adapted frame. -/
def gammaSize (D : UniformProduct S Λ) (p : D.times × Space) : ℝ :=
  √(∑ i, ∑ k, ∑ l, Gamma D.setting i k l p ^ 2)

variable (W : SignedFaces D) (σ : Sign) (θ : Sphere)

/-- The sizes of `θ`, `∇_P b`, `V(b)` and `Γ`. -/
def hessianSize : Fin 4 → D.times × Space → ℝ
  | 0 => W.sectionSize σ θ 0
  | 1 => W.sectionSize σ θ 1
  | 2 => W.sectionSize σ θ 2
  | 3 => gammaSize D

/-- The entries for `u_σ` and for `U = σu_σ` differ by the sign. -/
theorem frameH_sign (i k : Fin 3) (p : D.times × Space) :
    frameH D.setting (W.U σ) i k (p,θ) = σ.val * frameH D.setting (W.u σ) i k (p,θ) := by
  have hm {f : D.times × Space → ℝ} (hf : SmoothScalar A f) (q : D.times × Space)
      (x : TangentSpace A q) :
      mvfderiv A (fun q => σ.val * f q) q x = σ.val * mvfderiv A f q x := by
    have h := mvfderiv_fun_mul (I := A) (f := fun _ => σ.val) (g := f) (x := q)
      mdifferentiableAt_const (hf.mdifferentiable q)
    rw [mvfderiv_const,smul_zero,add_zero] at h
    rw [h]
    rfl
  have hu : SmoothScalar A fun q => W.u σ (q,θ) := (W.phase σ).smooth.fixed θ
  have hd : (fun q => frameD D.setting (W.U σ) k.succ (q,θ)) =
      fun q => σ.val * frameD D.setting (W.u σ) k.succ (q,θ) := funext fun q => hm hu q _
  have hs : SmoothScalar A fun q => frameD D.setting (W.u σ) k.succ (q,θ) :=
    (Strichartz.frameD_smooth D.setting (W.phase σ).smooth k.succ).fixed θ
  change mvfderiv A (fun q => frameD D.setting (W.U σ) k.succ (q,θ)) p _ = _
  rw [hd]
  exact hm hs p _

/-- `|(e_i(e_k u_σ))| ≤ 2|θ| + 4√2|∇_P b| + 4|V(b)| + 2|Γ|`. -/
theorem hessian_pointwise (p : D.times × Space) :
    √(∑ i, ∑ k, frameH D.setting (W.u σ) i k (p,θ) ^ 2) ≤
      2 * W.sectionSize σ θ 0 p + 4 * √2 * W.sectionSize σ θ 1 p +
        4 * |W.sectionSize σ θ 2 p| + 2 * gammaSize D p := by
  obtain ⟨f,hf⟩ := W.exists_frame σ θ p
  have h := (W.U_phase σ).frameH_le D.setting D.temporal D.setting.clock hf
  have hs : ∑ i, ∑ k, frameH D.setting (W.U σ) i k (p,θ) ^ 2 =
      ∑ i, ∑ k, frameH D.setting (W.u σ) i k (p,θ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [W.frameH_sign,mul_pow,sq σ.val,sign_square,one_mul]
  have hb := W.null_lapse σ p θ
  have hi : ((W.U_phase σ).b p θ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ ((W.U_phase σ).b_pos p θ) two_pos]
    exact (by norm_num : (2:ℝ)⁻¹ ≤ 1/2).trans hb.1
  have h₀ : 0 ≤ ((W.U_phase σ).b p θ)⁻¹ := (inv_pos.mpr ((W.U_phase σ).b_pos p θ)).le
  have hq : ((W.U_phase σ).b p θ)⁻¹ ^ 2 ≤ 4 := (pow_le_pow_left₀ h₀ hi 2).trans_eq (by norm_num)
  rw [hs] at h
  have e₀ : W.sectionSize σ θ 0 p = √(∑ a, ∑ c, W.bend σ θ p (f a) (f c) ^ 2) :=
    size₂_frame hf _
  have e₁ : W.sectionSize σ θ 1 p = √(∑ a, mvfderiv A (W.b σ θ) p (f a) ^ 2) := size₁_frame hf _
  refine h.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
  · rw [e₀]
    exact mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)
  · rw [e₁]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    nlinarith [Real.sqrt_nonneg 2]
  · exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)

/-- Every entry is at most six times the sum of the four sizes. -/
theorem entry_le (i k : Fin 3) (p : D.times × Space) :
    |frameH D.setting (W.u σ) i k (p,θ)| ≤ 6 * ∑ j, |W.hessianSize σ θ j p| := by
  have h₁ : |frameH D.setting (W.u σ) i k (p,θ)| ≤
      √(∑ i, ∑ k, frameH D.setting (W.u σ) i k (p,θ) ^ 2) := by
    refine Real.abs_le_sqrt ?_
    exact (Finset.single_le_sum (f := fun k => frameH D.setting (W.u σ) i k (p,θ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, frameH D.setting (W.u σ) i k (p,θ) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hs : 4 * √2 ≤ 6 := by
    have h : √2 ≤ 3/2 := (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ (3/2)^2)).trans_eq
      (Real.sqrt_sq (by norm_num))
    linarith
  have h₂ := le_abs_self (W.sectionSize σ θ 0 p)
  have h₃ : 0 ≤ W.sectionSize σ θ 1 p := Real.sqrt_nonneg _
  have h₄ := le_abs_self (gammaSize D p)
  have hm := mul_le_mul_of_nonneg_right hs h₃
  have he : ∑ j, |W.hessianSize σ θ j p| = |W.sectionSize σ θ 0 p| + |W.sectionSize σ θ 1 p| +
      |W.sectionSize σ θ 2 p| + |gammaSize D p| := Fin.sum_univ_four _
  rw [he,abs_of_nonneg h₃]
  refine (h₁.trans (W.hessian_pointwise σ θ p)).trans ?_
  nlinarith [abs_nonneg (W.sectionSize σ θ 0 p),abs_nonneg (W.sectionSize σ θ 2 p),
    abs_nonneg (gammaSize D p)]

theorem hessianSize_continuous (j : Fin 4) : Continuous (W.hessianSize σ θ j) := by
  have hc {f : D.times × Space → ℝ} (h : SmoothScalar A f) : Continuous f :=
    (Coarea.scalar_contMDiff h).continuous
  match j with
  | 0 => exact size₂_continuous fun Y Z hY hZ => W.smooth_bend σ θ hY hZ
  | 1 => exact size₁_continuous fun Y hY => W.smooth_db σ θ hY
  | 2 => exact hc (W.smooth_db σ θ (W.smooth_V σ θ))
  | 3 => exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        (hc (D.setting.smooth_r i l k)).pow 2)

theorem entry_continuous (i k : Fin 3) :
    Continuous fun p => frameH D.setting (W.u σ) i k (p,θ) :=
  (Coarea.scalar_contMDiff ((Strichartz.frameH_smooth D.setting (W.phase σ).smooth i k).fixed
    θ)).continuous

/-- The section bound: the entries have the bound `6M` where the four sizes have the bound `M`. -/
theorem entry_norm {M : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (μ : Measure (D.times × Space))
    (h : ∑ j, eLpNorm (W.hessianSize σ θ j) q μ ≤ ENNReal.ofReal M) (i k : Fin 3) :
    eLpNorm (fun p => frameH D.setting (W.u σ) i k (p,θ)) q μ ≤ ENNReal.ofReal (6*M) := by
  let G (p : D.times × Space) : ℝ := ∑ j, |W.hessianSize σ θ j p|
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := G) (c := 6)
    (.of_forall fun p => ?_) q).trans ?_
  · rw [Real.norm_eq_abs,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact W.entry_le σ θ i k p
  · rw [ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul' le_rfl (le_trans ?_ h)
    have he : G = ∑ j, fun p => |W.hessianSize σ θ j p| :=
      funext fun p => (Finset.sum_apply p _ fun j p => |W.hessianSize σ θ j p|).symm
    rw [he]
    refine (eLpNorm_sum_le (fun j _ =>
      (W.hessianSize_continuous σ θ j).abs.aestronglyMeasurable) hq).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ => eLpNorm_norm (W.hessianSize σ θ j)

/-- **The frame Hessian on restricted faces.** The number `M` bounds the sums of the section norms
of `θ, ∇_P b, V(b), Γ` in `L²` and `L⁴`. All entries `e_i(e_k u_σ)` have the bound `6M` in `L²` on
the sections and in `L⁴` on every time window of the face. On a singleton the second norm is zero
by `singleton_norm`. -/
theorem frame_hessian {M : ℝ} (h : ∀ q : ℝ≥0∞, q = 2 ∨ q = 4 → ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
      ∀ t ∈ Icc 0 S, ∑ j, eLpNorm (W.hessianSize σ θ j) q (W.area σ θ v t) ≤ ENNReal.ofReal M)
    (σ : Sign) (θ : Sphere) (v : ℝ) (i k : Fin 3) :
    (∀ t ∈ Icc 0 S, eLpNorm (fun p => frameH D.setting (W.u σ) i k (p,θ)) 2 (W.area σ θ v t) ≤
        ENNReal.ofReal (6*M)) ∧
      ∀ r s : ℝ, Icc r s ⊆ Icc 0 S → eLpNorm (fun p => frameH D.setting (W.u σ) i k (p,θ)) 4
        ((W.faceMeasure σ θ v).restrict (window D r s)) ≤ ENNReal.ofReal (6*M) := by
  refine ⟨fun t ht => W.entry_norm σ θ (by norm_num) _ (h 2 (.inl rfl) σ θ v t ht) i k,
    fun r s hrs => ?_⟩
  have hw := W.window_norm σ θ (v := v) (W.entry_continuous σ θ i k).measurable (q := 4)
    (by norm_num) (by norm_num) hrs fun t ht =>
      W.entry_norm σ θ (by norm_num) _ (h 4 (.inr rfl) σ θ v t (hrs ht)) i k
  refine hw.trans ((mul_le_mul' (ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr ?_)
    (by positivity)) le_rfl).trans_eq (one_mul _))
  rcases le_or_gt r s with hr | hr
  · have h₁ := (hrs ⟨le_rfl,hr⟩).1
    have h₂ := (hrs ⟨hr,le_rfl⟩).2
    linarith [D.time]
  · linarith

/-! ### Positive-length restrictions -/

section Leaves

variable {P : D.times → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace Space (P r)]
    [∀ r, IsManifold 𝓘(ℝ,Space) ∞ (P r)] {j : ∀ r, P r → D.times × Space}
    [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)]
    (h : Coarea.SignedPhase (V := Space) A D.field D.times (cutClock D.times) P j σ.val
      fun p => W.u σ (p,θ))

/-- The section areas and the face measures of the levels of `u_σ` do not depend on the
parametrization of the slices. -/
theorem leaf_measures (c : ℝ) : (∀ t ∈ Icc 0 S, h.sectionArea t c = W.area σ θ (σ.val*c) t) ∧
    h.face c = W.faceMeasure σ θ (σ.val*c) := by
  let C := FaceChart.angular W σ θ (planeBasis θ) (σ.val*c)
  have hs : σ.val * (σ.val * c) = c := by rw [← mul_assoc,sign_square,one_mul]
  have hc : C.slab.carrier = {p | W.u σ (p,θ) = c ∧ cutClock D.times p ∈ Icc 0 S} := by
    rw [C.phase_carrier,hs]
  refine ⟨fun t ht => ?_,?_⟩
  · rw [C.area_eq ht]
    exact h.sectionArea_chart C.slab hc Subset.rfl ht
  · have hf := h.face_chart C.slab hc Subset.rfl
    have hu : cutClock D.times ⁻¹' Icc 0 S = univ := eq_univ_of_forall fun p => p.1.property
    rw [hu,Measure.restrict_univ] at hf
    exact hf.trans C.face_eq.symm

end Leaves

section Restriction

open TimeCut (Cut)

attribute [local instance] ReferenceCut.leafCharts ReferenceCut.leafManifold

variable {r s : ℝ} (hrs : r < s)
    (hK : (Time.Domain.closedInterval hrs).carrier ⊆ D.times.carrier)

/-- The restriction of `u_σ` to a time window is a signed phase of the framed slab. -/
theorem restricted_phase :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    Strichartz.Phase (𝓡∂ 4) (C.metric D.field) (TimeCut.restricted (cutClock D.times) K) σ.val
      (fun w => W.u σ (w.1.val,w.2)) :=
  (W.fixed σ).restrict_phase hrs hK (D.cutting hrs hK)

/-- The entries of the restricted phase are the restricted entries. -/
theorem restricted_entry (i k : Fin 3) :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    ∀ p : Cut (cutClock D.times) K,
      frameH (D.framed_slab hrs hK).setting (fun w => W.u σ (w.1.val,w.2)) i k (p,θ) =
        frameH D.setting (W.u σ) i k (p.val,θ) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro p
  let F := D.framed_slab hrs hK
  have hm {f : D.times × Space → ℝ} (hf : SmoothScalar A f) (q : Cut (cutClock D.times) K)
      (α : Fin 4) : mvfderiv (𝓡∂ 4) (f ∘ Subtype.val) q (F.setting.e α q) =
        mvfderiv A f q.val (D.setting.e α q.val) :=
    (C.scalar_deriv hf.mdifferentiable q _).trans
      (congrArg (mvfderiv A f q.val) (D.cutFrame_map hrs hK q α))
  have hu : SmoothScalar A fun q => W.u σ (q,θ) := (W.phase σ).smooth.fixed θ
  have hd : (fun q : Cut (cutClock D.times) K =>
      frameD F.setting (fun w => W.u σ (w.1.val,w.2)) k.succ (q,θ)) =
        (fun q => frameD D.setting (W.u σ) k.succ (q,θ)) ∘ Subtype.val := funext fun q => hm hu q _
  have hs : SmoothScalar A fun q => frameD D.setting (W.u σ) k.succ (q,θ) :=
    (Strichartz.frameD_smooth D.setting (W.phase σ).smooth k.succ).fixed θ
  change mvfderiv (𝓡∂ 4) (fun q : Cut (cutClock D.times) K =>
    frameD F.setting (fun w => W.u σ (w.1.val,w.2)) k.succ (q,θ)) p _ = _
  rw [hd]
  exact hm hs p _

/-- The measures of the restricted phase are the restrictions of the intrinsic ones. -/
theorem restricted_measures (c : ℝ) :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    let F := D.framed_slab hrs hK
    let U := W.restricted_phase σ hrs hK
    (∀ τ : K, (U.sectionArea F θ τ c).map Subtype.val = W.area σ θ (σ.val*c) τ) ∧
      (U.faceMeasure F θ c).map Subtype.val =
        (W.faceMeasure σ θ (σ.val*c)).restrict (window D r s) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro F U
  have h₀ := (W.phase σ).fixed D.space.slab cut_clock θ
  have hm := W.leaf_measures σ θ h₀ c
  refine ⟨fun τ => ?_,?_⟩
  · rw [← hm.1 τ (hK τ.property)]
    exact h₀.null.cut_section C D.space hK τ (-σ.val * c)
  · rw [← hm.2]
    exact Coarea.SignedPhase.cut_face C D.space hK h₀ c

/-- **The hypotheses (Ht) and (H4)** on every positive-length restriction, with the number `6M`. -/
theorem restricted_hessian {M : ℝ}
    (h : ∀ q : ℝ≥0∞, q = 2 ∨ q = 4 → ∀ (σ : Sign) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 S,
      ∑ j, eLpNorm (W.hessianSize σ θ j) q (W.area σ θ v t) ≤ ENNReal.ofReal M) :
    let K := Time.Domain.closedInterval hrs
    let C := D.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
    letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
    let F := D.framed_slab hrs hK
    let U := W.restricted_phase σ hrs hK
    Strichartz.Inputs.hessianTrace F U ≤ ENNReal.ofReal (6*M) ∧ Strichartz.Inputs.Ht F U ∧
      Strichartz.Inputs.H4 F U (6*M).toNNReal := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro F U
  have he (i k : Fin 3) (θ : Sphere) (q : ℝ≥0∞) (μ : Measure (Cut (cutClock D.times) K)) :
      eLpNorm (fun p => frameH F.setting (fun w => W.u σ (w.1.val,w.2)) i k (p,θ)) q μ =
        eLpNorm (fun p => frameH D.setting (W.u σ) i k (p,θ)) q (μ.map Subtype.val) := by
    rw [eLpNorm_map_measure (W.entry_continuous σ θ i k).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable]
    exact congrArg (eLpNorm · q μ) (funext (W.restricted_entry σ θ hrs hK i k))
  have ht : Strichartz.Inputs.hessianTrace F U ≤ ENNReal.ofReal (6*M) :=
    iSup_le fun i => iSup_le fun k => iSup_le fun τ => iSup_le fun θ => iSup_le fun c => by
      rw [he i k θ 2,(W.restricted_measures σ θ hrs hK c).1 τ]
      exact (W.frame_hessian h σ θ _ i k).1 τ (hK τ.property)
  refine ⟨ht,ht.trans_lt ENNReal.ofReal_lt_top,fun i k θ c => ?_⟩
  rw [he i k θ 4,(W.restricted_measures σ θ hrs hK c).2]
  exact (W.frame_hessian h σ θ _ i k).2 r s hK

end Restriction

end Curvature.Optical.SignedFaces
