import Curvature.ProductSlab.Completed.LevelLebesgue

/-!
# Tangent fields of the faces and their divergence

For `st:fd160-1:face-limit`, step 3. The fields `E_k = e_k + N_kT` are tangent to all levels of the
phase and span their tangent spaces, so a compactly supported smooth tangent field on the interior
of a face is `Y = ∑ Y_kE_k` with smooth `Y_k = 𝐠(Y,e_k)`. In coordinates its divergence for the face
measure is `κ⁻¹∂_α(κY^α)` with `κ = n(det g)^{1/2}|dw|`, because `dt dx = dw κ⁻¹dν`. Section tangent
fields are the ones with `∑ N_kY_k = 0`, and `Y_k = ψN_k` is the field `ψℓ`. Partial integration for
functions which are smooth in the open strip is the divergence theorem on the levels.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (gram)
open Optical.NormalizedPhase.Interval
open Restart.Completed (axes)
open Wave (Point dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ}

namespace Framed

variable (D : Framed S) (W : Window S)

/-- The density `(det g)^{1/2}` as a function on `ℝ × ℝ³`. -/
def densityAt (z : ℝ × Space) : ℝ := √(gram (D.leaf z.1 z.2) (axes 3)).det

theorem densityAt_incl (q : W.J × Space) : D.densityAt (incl q) = D.density W q := by
  have h := D.form_positive W q.1 q.2
  rw [density_form D W q]
  refine Eq.trans ?_ (metricDensity_of_positive (EuclideanSpace.basisFun (Fin 3) ℝ) h.symm
    h.pos).symm
  have he : D.leaf (incl q).1 = D.form W q.1 := D.leaf_eq W q.1
  rw [densityAt,he]
  rfl

theorem densityAt_smooth : ContDiffOn ℝ ∞ D.densityAt (Wave.Normal.strip W.a W.b) := by
  refine (smooth_det (matrix_smooth fun i j => ?_)).sqrt fun z hz => ?_
  · exact contDiffOn_clm_apply.mp (contDiffOn_clm_apply.mp (D.leaf_smooth W) _) _
  · have h := D.density_pos W (⟨z.1,hz.1⟩,z.2)
    rw [← D.densityAt_incl W] at h
    exact (Real.sqrt_pos.mp h).ne'

end Framed

variable {D : Data S} {W : Window S}

theorem timeD_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × Space → E}
    (hf : ContDiffOn ℝ ∞ f (Wave.Normal.strip W.a W.b)) :
    ContDiffOn ℝ ∞ (timeD W.a W.b f) (Wave.Normal.strip W.a W.b) :=
  (smooth_timeD W.lt isOpen_univ (hf.mono inter_subset_left)).mono fun p hp => ⟨hp,mem_univ p⟩

namespace Face

/-- A smooth vector field with compact support on the interior of a face. The functions are the
components `Y_k` in the field `Y = ∑ Y_k(e_k + N_kT)`. -/
structure Field (H : Face D W) where
  comp : Fin 3 → ℝ × Space → ℝ
  smooth : ∀ k, ContDiff ℝ ∞ (comp k)
  compact : ∀ k, HasCompactSupport (comp k)
  support : ∀ k, tsupport (comp k) ⊆ openStrip H.r H.r'

variable (H : Face D W)

theorem window_a : W.a ≤ H.r := (H.sub ⟨le_rfl,H.lt.le⟩).1

theorem window_b : H.r' ≤ W.b := (H.sub ⟨H.lt.le,le_rfl⟩).2

theorem open_sub : (openStrip H.r H.r' : Set (ℝ × Space)) ⊆ openStrip W.a W.b :=
  prod_mono (Ioo_subset_Ioo H.window_a H.window_b) Subset.rfl

namespace Field

variable {H} (Y : H.Field)

/-- The coordinate components `κY^α`. Since `e_kw = -N_k|dw|` and `∂_tw = n|dw|` they are
`-(det g)^{1/2}∑ Y_ke_kw` for the time and `(det g)^{1/2}∂_tw∑ Y_ke_k^i` for the space
components. -/
def weighted : Fin 4 → ℝ × Space → ℝ :=
  Fin.cases (fun z => ∑ k, (-(D.densityAt z * D.frameD k H.phaseAt z)) * Y.comp k z)
    fun i z => ∑ k, (D.densityAt z * timeD W.a W.b H.phaseAt z * D.legAt k z i) * Y.comp k z

/-- The divergence of Y for the measure `dν_H = n dt dA_t` of the face. -/
def divergence (q : W.J × Space) : ℝ :=
  (H.factor q)⁻¹ * ∑ i, fderiv ℝ (Y.weighted i) (incl q) (direction (d := 3) i)

theorem support_open (k : Fin 3) : tsupport (Y.comp k) ⊆ openStrip W.a W.b :=
  (Y.support k).trans H.open_sub

theorem comp_zero {z : ℝ × Space} (hz : z ∉ ⋃ k, tsupport (Y.comp k)) (k : Fin 3) :
    Y.comp k z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (mem_iUnion.mpr ⟨k,h⟩)

theorem closed : IsClosed (⋃ k, tsupport (Y.comp k)) :=
  isClosed_iUnion_of_finite fun k => isClosed_tsupport (Y.comp k)

theorem isCompact : IsCompact (⋃ k, tsupport (Y.comp k)) :=
  isCompact_iUnion fun k => (Y.compact k).isCompact

theorem combination {c : Fin 3 → ℝ × Space → ℝ}
    (hc : ∀ k, ContDiffOn ℝ ∞ (c k) (Wave.Normal.strip W.a W.b)) :
    ContDiff ℝ ∞ (fun z => ∑ k, c k z * Y.comp k z) ∧
      HasCompactSupport (fun z => ∑ k, c k z * Y.comp k z) ∧
      tsupport (fun z => ∑ k, c k z * Y.comp k z) ⊆ ⋃ k, tsupport (Y.comp k) := by
  have hz (z) (hz : z ∉ ⋃ k, tsupport (Y.comp k)) : ∑ k, c k z * Y.comp k z = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [Y.comp_zero hz,mul_zero]
  refine ⟨ContDiff.sum fun k _ => ?_,HasCompactSupport.intro Y.isCompact hz,
    tsupport_le Y.closed hz⟩
  have h := cut_contDiff (openStrip W.a W.b).isOpen (Y.smooth k) (Y.support_open k)
    ((hc k).mono openStrip_subset)
  exact (funext fun z => mul_comm _ _ : (fun z => Y.comp k z • c k z) = _) ▸ h

theorem weighted_properties (i : Fin 4) : ContDiff ℝ ∞ (Y.weighted i) ∧
    HasCompactSupport (Y.weighted i) ∧
      tsupport (Y.weighted i) ⊆ ⋃ k, tsupport (Y.comp k) := by
  have hd := D.densityAt_smooth W
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Y.combination fun k => (hd.mul (Framed.frameD_smooth H.phaseAt_smooth k)).neg
  · exact Y.combination fun k => (hd.mul (timeD_smooth H.phaseAt_smooth)).mul
      (D.leg_component W k i)

/-- The derivative of f along the coordinate field `κY`. -/
theorem weighted_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × Space → E}
    {z : ℝ × Space} (hz : z ∈ openStrip W.a W.b) (hf : DifferentiableAt ℝ f z) :
    ∑ i, Y.weighted i z • fderiv ℝ f z (direction (d := 3) i) =
      D.densityAt z • ∑ k, Y.comp k z • (timeD W.a W.b H.phaseAt z • D.frameD k f z -
        D.frameD k H.phaseAt z • timeD W.a W.b f z) := by
  have h₀ := (interior_timeD open_strip hz hf).symm
  have h₁ (i : Fin 3) := (interior_dx open_strip hz hf i).symm
  rw [Fin.sum_univ_succ,h₀]
  simp only [h₁]
  change (∑ k, (-(D.densityAt z * D.frameD k H.phaseAt z)) * Y.comp k z) • _ +
    ∑ i, (∑ k, (D.densityAt z * timeD W.a W.b H.phaseAt z * D.legAt k z i) * Y.comp k z) • _ = _
  simp only [Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_sub,smul_sub]
  simp only [Framed.frameD,Finset.smul_sum,smul_smul]
  rw [sub_eq_neg_add,← neg_smul]
  refine congrArg₂ (· + ·) (congrArg (· • _) ?_)
    (Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_) <;> ring

end Field

/-- The components of the gradient `∇_Pf` along the sections of the face in the frame of the
leaves, for a function f on the strip. -/
def gradOf (f : ℝ × Space → ℂ) (k : Fin 3) (q : W.J × Space) : ℂ :=
  D.frameD k f (incl q) - H.normalComp k q • ∑ i, H.normalComp i q • D.frameD i f (incl q)

/-- The derivative `ℓf = Tf + ∑ N_ie_if` for a function f on the strip. -/
def rayOf (f : ℝ × Space → ℂ) (q : W.J × Space) : ℂ :=
  (D.lapseAt (incl q))⁻¹ • timeD W.a W.b f (incl q) +
    ∑ i, H.normalComp i q • D.frameD i f (incl q)

/-- `N·∇_Pf = 0`. -/
theorem gradOf_tangent (f : ℝ × Space → ℂ) (q : W.J × Space) :
    ∑ k, H.normalComp k q • H.gradOf f k q = 0 := by
  simp only [gradOf,smul_sub,Finset.sum_sub_distrib,smul_smul]
  rw [← Finset.sum_smul,show ∑ k, H.normalComp k q * H.normalComp k q = 1 by
    simpa only [pow_two] using H.normalComp_unit q,one_smul,sub_self]

/-- `e_kf + N_kTf = (∇_Pf)_k + N_kℓf`. -/
theorem frame_split (f : ℝ × Space → ℂ) (k : Fin 3) (q : W.J × Space) :
    H.gradOf f k q + H.normalComp k q • H.rayOf f q = D.frameD k f (incl q) +
      H.normalComp k q • (D.lapseAt (incl q))⁻¹ • timeD W.a W.b f (incl q) := by
  rw [gradOf,rayOf,smul_add]
  abel

/-- The pairing of the pair `(∇_Pu,ℓu) = (U,V)` with a tangent field, `Yu = ∑ Y_k(U_k + N_kV)`. -/
def pair (Y : H.Field) (U : Fin 3 → W.J × Space → ℂ) (V : W.J × Space → ℂ) (q : W.J × Space) : ℂ :=
  ∑ k, Y.comp k (incl q) • (U k q + H.normalComp k q • V q)

variable {f : ℝ × Space → ℂ}

theorem open_parts (hf : ContDiffOn ℝ ∞ f (openStrip W.a W.b)) (Y : H.Field) (q : W.J × Space) :
    (H.factor q)⁻¹ • ∑ i, fderiv ℝ (fun z => Y.weighted i z • f z) (incl q)
      (direction (d := 3) i) =
        H.pair Y (H.gradOf f) (H.rayOf f) q + Y.divergence q • f (incl q) := by
  by_cases hq : incl q ∈ openStrip W.a W.b
  · have hd : DifferentiableAt ℝ f (incl q) := open_differentiable (hf.of_le (by simp)) hq
    have h₁ (i) : fderiv ℝ (fun z => Y.weighted i z • f z) (incl q) (direction (d := 3) i) =
        Y.weighted i (incl q) • fderiv ℝ f (incl q) (direction (d := 3) i) +
          fderiv ℝ (Y.weighted i) (incl q) (direction (d := 3) i) • f (incl q) := by
      rw [fderiv_fun_smul (((Y.weighted_properties i).1.differentiable (by simp)) _) hd]
      rfl
    simp only [h₁]
    rw [Finset.sum_add_distrib,Y.weighted_deriv hq hd,smul_add,← Finset.sum_smul,smul_smul,
      smul_smul,Field.divergence]
    refine congrArg (· + _) ?_
    rw [pair,Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [H.frame_split,H.phase_timeD,H.phase_frameD,D.densityAt_incl W,D.lapseAt_eq W]
    have h₁ := (D.n_pos W q).ne'
    have h₂ := (D.density_pos W q).ne'
    have h₃ := (H.null.b_pos q).ne'
    have e₁ : (H.factor q)⁻¹ * D.density W q * (D.n W q * (H.null.b q)⁻¹) = 1 := by
      rw [factor]
      field_simp
    have e₂ : (H.factor q)⁻¹ * D.density W q * (H.normalComp k q * (H.null.b q)⁻¹) =
        H.normalComp k q * (D.n W q)⁻¹ := by
      rw [factor]
      field_simp
    rw [smul_comm,neg_smul,sub_neg_eq_add,smul_add,smul_smul _ (D.n W q * _),e₁,one_smul,
      smul_smul _ (H.normalComp k q * _),e₂,smul_smul]
  · have hz : incl q ∉ ⋃ k, tsupport (Y.comp k) := fun h => hq (iUnion_subset Y.support_open h)
    have h₁ (i) : (fun z => Y.weighted i z • f z) =ᶠ[𝓝 (incl q)] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h =>
        hz ((Y.weighted_properties i).2.2 h)] with z h
      rw [h,Pi.zero_apply,zero_smul]
    have h₂ (i) : fderiv ℝ (Y.weighted i) (incl q) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        hz ((Y.weighted_properties i).2.2 (tsupport_fderiv_subset ℝ h))
    have h₃ : H.pair Y (H.gradOf f) (H.rayOf f) q = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [Y.comp_zero hz,zero_smul]
    have h₄ (i) : fderiv ℝ (fun z => Y.weighted i z • f z) (incl q) = 0 := by
      rw [(h₁ i).fderiv_eq,fderiv_fun_const]
      rfl
    simp only [h₃,h₄,Field.divergence,h₂,zero_apply,Finset.sum_const_zero,smul_zero,mul_zero,
      zero_smul,add_zero]

end Face
end Curvature.ProductSlab
