import Curvature.Optical.Alignment.NormalCoefficients

/-!
# The energy of the coefficients of the normal derivative

The coefficient inequality of Lemma `st:fd115-3:normal-coefficients` for `S > 0`. The lists are
`a = (ϑ_mW)_e` and `na`, where W is read as the covector `W♭`. All constants depend on K and Λ.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated (graphConstant)
open Optical.AngularGeometry
open Optical.NormalData (Event Sign)
open Sharp (slab)
open Sharp.Euclidean (energy)
open Sharp.Frame (ListSpace Regular SlabField Word spatialGradient)
open Sobolev (axis classicalGradient)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

/-- The cost of the section derivative of the cutoff components of W. -/
def normalSlope (K Λ : ℝ) : ℝ := entryCost K (graphConstant K Λ) 1 * (K+K)

/-- The constant of Lemma `st:fd115-3:normal-coefficients` for `S > 0`. -/
def normalConstant (K Λ : ℝ) : ℝ :=
  (√2*K + normalSlope K Λ + K*√(graphConstant K Λ) + (K*√(graphConstant K Λ) + normalSlope K Λ)) +
    K + ((K + normalSlope K Λ + K) + (K + (normalSlope K Λ + K*(√(2*K)*K)) + K))

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)
  (x₀ : Space) (m : ℕ) (v : planeAt θ)

/-- The cutoff components `a = (ϑ_mW)_e` in the parallel frame of the face. -/
def normalList : ℝ × R₂ → ListSpace (0+1) :=
  (D.planar σ θ c).A.entries fun z => D.cutoff σ θ c x₀ m z.2 • D.faceW σ θ c v z

/-- The lapse on the face. -/
def faceLapse (z : ℝ × R₂) : ℝ := D.T.slab.n ((D.chart σ θ).face c z)

/-- The list `na`. -/
def lapsedList (z : ℝ × R₂) : ListSpace (0+1) :=
  D.faceLapse σ θ c z • D.normalList σ θ c x₀ m v z

theorem normalList_eq (z : ℝ × R₂) : D.normalList σ θ c x₀ m v z =
    D.cutoff σ θ c x₀ m z.2 • (D.planar σ θ c).A.entries (D.faceW σ θ c v) z :=
  map_smul _ _ _

theorem graph_cutoffs_face : GraphCutoffs K Λ S (D.X σ θ c)
    (fun t y => (D.chart σ θ).density (t,(c,y))) x₀ (D.cutoff σ θ c x₀) :=
  ((D.transported_face σ θ c).2.2.2.2.2.2 x₀).1

/-- The size of the cutoffs with index at most 3. -/
theorem cutoff_bounds (hm : m ≤ 3) : 0 ≤ graphConstant K Λ ∧
    (∀ y, |D.cutoff σ θ c x₀ m y| ≤ 1) ∧
    (∀ y, ‖fderiv ℝ (D.cutoff σ θ c x₀ m) y‖ ≤ graphConstant K Λ) ∧
    volume (tsupport (D.cutoff σ θ c x₀ m)) ≤ ENNReal.ofReal (graphConstant K Λ) := by
  have H := D.graph_cutoffs_face σ θ c x₀
  have h := H.derivatives m hm
  refine ⟨(by positivity : (0:ℝ) ≤ _).trans (h 0),fun y => abs_le.mpr
    ⟨by linarith [(H.range m y).1],(H.range m y).2⟩,fun y => ?_,H.area m hm⟩
  have := h y
  linarith [abs_nonneg (D.cutoff σ θ c x₀ m y),
    norm_nonneg (fderiv ℝ (fderiv ℝ (D.cutoff σ θ c x₀ m)) y)]

theorem normalList_smooth : ContDiffOn ℝ ∞ (D.normalList σ θ c x₀ m v) 𝓧 := by
  have hf := (D.planar σ θ c).A.smooth_entries
    (D.toBackground.flatW_smooth σ θ v (C := D.chart σ θ) (c := c))
  have hϑ := ((D.graph_cutoffs_face σ θ c x₀).smooth m).comp (contDiff_snd (E := ℝ) (F := R₂))
  exact (hϑ.contDiffOn.smul hf).congr fun z _ => D.normalList_eq σ θ c x₀ m v z

theorem faceLapse_smooth : ContDiffOn ℝ ∞ (D.faceLapse σ θ c) 𝓧 := by
  have hn : ContDiffOn ℝ ∞ D.T.slab.n (Slab.side (Icc 0 S) Space) :=
    fun q hq => D.T.slab.lapse_smoothWithin hq.1
  exact hn.comp (face_smooth (D.chart σ θ) c) fun z hz => ⟨hz.1,mem_univ _⟩

theorem lapsedList_smooth : ContDiffOn ℝ ∞ (D.lapsedList σ θ c x₀ m v) 𝓧 :=
  (D.faceLapse_smooth σ θ c).smul (D.normalList_smooth σ θ c x₀ m v)

theorem normalList_support {z : ℝ × R₂} (hz : z.2 ∉ tsupport (D.cutoff σ θ c x₀ m)) :
    D.normalList σ θ c x₀ m v z = 0 ∧ D.lapsedList σ θ c x₀ m v z = 0 := by
  have h : D.normalList σ θ c x₀ m v z = 0 := by
    rw [normalList_eq,image_eq_zero_of_notMem_tsupport hz,zero_smul]
  exact ⟨h,by rw [lapsedList,h,smul_zero]⟩

theorem faceLapse_le {z : ℝ × R₂} (hz : z ∈ 𝓧) : |D.faceLapse σ θ c z| ≤ 1 := by
  have hn : D.n ((D.chart σ θ).face c z) ∈ Icc (1/2:ℝ) 1 := D.lapse _ ⟨hz.1,mem_univ _⟩
  change |D.n ((D.chart σ θ).face c z)| ≤ 1
  rw [abs_of_nonneg (by linarith [hn.1])]
  exact hn.2

section Bounds
variable {v m} {t : ℝ} (hv : ‖v‖ = 1) (hm : m ≤ 3)
include hv hm

theorem normalList_le (ht : t ∈ Icc 0 S) (y : R₂) : ‖D.normalList σ θ c x₀ m v (t,y)‖ ≤ K := by
  rw [normalList_eq,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((D.cutoff_bounds σ θ c x₀ m hm).2.1 y)).trans
    (D.faceW_le σ θ c hv ht y)

theorem lapsedList_le (ht : t ∈ Icc 0 S) (y : R₂) : ‖D.lapsedList σ θ c x₀ m v (t,y)‖ ≤ K := by
  rw [lapsedList,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (D.faceLapse_le σ θ c ⟨ht,mem_univ _⟩)).trans
    (D.normalList_le σ θ c x₀ hv hm ht y)

theorem normalList_two (ht : t ∈ Icc 0 S) :
    eLpNorm (fun y => D.normalList σ θ c x₀ m v (t,y)) 2 volume ≤
      ENNReal.ofReal (K*√(graphConstant K Λ)) := by
  obtain ⟨hG,-,-,hA⟩ := D.cutoff_bounds σ θ c x₀ m hm
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have hs : Function.support (fun y => D.normalList σ θ c x₀ m v (t,y)) ⊆
      tsupport (D.cutoff σ θ c x₀ m) := fun y hy => by
    by_contra h
    exact hy (D.normalList_support σ θ c x₀ m v (z := (t,y)) h).1
  rw [← eLpNorm_restrict_eq_of_support_subset hs]
  refine (eLpNorm_le_of_ae_bound (.of_forall (D.normalList_le σ θ c x₀ hv hm ht))).trans ?_
  rw [Measure.restrict_apply_univ,mul_comm,ENNReal.ofReal_mul hK,Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg hG (by norm_num),ENNReal.toReal_ofNat,one_div]
  gcongr

theorem normalList_gradient (ht : t ∈ Icc 0 S) :
    eLpNorm (classicalGradient fun y => D.normalList σ θ c x₀ m v (t,y)) 2 volume ≤
      ENNReal.ofReal (normalSlope K Λ) := by
  obtain ⟨hG,h₁,h₂,h₃⟩ := D.cutoff_bounds σ θ c x₀ m hm
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have hB := D.toBackground.flatW_smooth σ θ v (C := D.chart σ θ) (c := c)
  have hF : Regular fun y => D.faceW σ θ c v (t,y) := fun I J => contDiffOn_univ.mp
    ((hB I J).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)
  have he : (fun y => D.normalList σ θ c x₀ m v (t,y)) = fun y => D.cutoff σ θ c x₀ m y •
      ((D.planar σ θ c).A.leaf t ht).list (fun y => D.faceW σ θ c v (t,y)) y :=
    funext fun y => D.normalList_eq σ θ c x₀ m v (t,y)
  rw [he]
  refine cut_gradient_bound _ hF ((D.graph_cutoffs_face σ θ c x₀).smooth m) hG hK hK h₁ h₂ h₃
    (D.faceW_le σ θ c hv ht) ?_
  refine (eLpNorm_norm _).symm.trans_le ((D.normal_slice σ θ c hv ht).1.trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK D.range.2)

omit hv in
/-- The time derivative of the components, since the frame is parallel. -/
theorem normalList_rate (ht : t ∈ Icc 0 S) (y : R₂) :
    ‖slabRate S (D.normalList σ θ c x₀ m v) (t,y)‖ ≤
      √2 * D.toBackground.lengthW σ θ v (t,D.X σ θ c t y) := by
  let F := D.faceW σ θ c v
  have hl : HasDerivWithinAt (fun r : ℝ => ((r,y) : ℝ × R₂)) (1,0) (Icc 0 S) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ y)
  have h₁ : HasDerivWithinAt (fun r => D.normalList σ θ c x₀ m v (r,y))
      (slabRate S (D.normalList σ θ c x₀ m v) (t,y)) (Icc 0 S) t :=
    ((D.normalList_smooth σ θ c x₀ m v (t,y) ⟨ht,mem_univ y⟩).differentiableWithinAt
      (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t hl (time_line y)
  have h₂ : HasDerivWithinAt (fun r => D.normalList σ θ c x₀ m v (r,y))
      (D.cutoff σ θ c x₀ m y • (D.planar σ θ c).A.entries ((D.planar σ θ c).A.Dt F) (t,y))
        (Icc 0 S) t :=
    (((D.planar σ θ c).A.components_time (D.toBackground.flatW_smooth σ θ v) ht y).const_smul
      (D.cutoff σ θ c x₀ m y)).congr (fun r _ => D.normalList_eq σ θ c x₀ m v (r,y))
        (D.normalList_eq σ θ c x₀ m v (t,y))
  rw [(uniqueDiffOn_Icc D.T.pos t ht).eq_deriv _ h₁ h₂,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((D.cutoff_bounds σ θ c x₀ m hm).2.1 y)).trans
    (D.toBackground.timeW_magnitude σ θ v (D.planar σ θ c) (z := (t,y)) ht)

theorem normalList_rate_two : eLpNorm (slabRate S (D.normalList σ θ c x₀ m v)) 2 (slab S) ≤
    ENNReal.ofReal (√2*K) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  refine slab_two_le (strip_measurable (slabRate_continuous D.T.pos
    (D.normalList_smooth σ θ c x₀ m v))) D.time fun t ht => ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun y =>
    D.toBackground.lengthW σ θ v (t,D.X σ θ c t y)) (.of_forall fun y =>
      (D.normalList_rate σ θ c x₀ hm ht y).trans (mul_le_mul_of_nonneg_left (le_abs_self _)
        (Real.sqrt_nonneg 2))) 2).trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact mul_le_mul_right ((D.lengthW_slice σ θ c hv ht fun y => le_rfl).trans
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK D.range.2))) _

end Bounds

theorem ae_strip : ∀ᵐ z ∂(slab S : Measure (ℝ × R₂)), z ∈ 𝓧 := by
  rw [Sharp.slab_closed]
  exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)

/-- The slab bound of the gradient of the lapse by the energies of κ and κ̄. -/
theorem faceLapse_gradient : eLpNorm (slabGradient (D.faceLapse σ θ c)) 2 (slab S) ≤
    ENNReal.ofReal (√(2*K)*K) := by
  let Q := D.planar σ θ c
  let F := (D.chart σ θ).planeField c (kappaField D.T σ θ)
  let G := (D.chart σ θ).planeField c (kappaBarField D.T σ θ)
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have hE : Q.A.energy F + Q.A.energy G ≤ ENNReal.ofReal K := by
    refine le_trans ?_ ((D.ordinary σ θ c).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK D.range.2)))
    refine le_trans ?_ (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    exact add_le_add_left (le_add_self (a := faceE Q (kappaField D.T σ θ))) _
  have hm {a b : ℕ} {H : SlabField a b} (h : Q.A.energy H ≤ ENNReal.ofReal K) :
      AEStronglyMeasurable (Q.A.magnitude H) (slab S) := by
    by_cases hn : Nonempty (Q.A.Bulk H)
    · exact hn.some.value_mem.1.norm
    · rw [Q.A.energy_outside hn] at h
      exact absurd h ENNReal.ofReal_lt_top.not_ge
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := √(2*K)) (g := fun z =>
    Q.A.magnitude F z + Q.A.magnitude G z) ?_ 2).trans ?_
  · filter_upwards [ae_strip (S := S)] with z hz
    exact (Q.lapse_gradient_le hz (D.faceLapse_le σ θ c hz)).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _))
  · rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine mul_le_mul_right ((eLpNorm_add_le (hm (le_self_add.trans hE))
      (hm (le_add_self.trans hE)) one_le_two).trans ((add_le_add ?_ ?_).trans hE)) _
    · exact two_le_energy Q.A F
    · exact two_le_energy Q.A G

section Bounds
variable {v m} (hv : ‖v‖ = 1) (hm : m ≤ 3)
include hv hm

theorem normalList_slope : eLpNorm (slabGradient (D.normalList σ θ c x₀ m v)) 2 (slab S) ≤
    ENNReal.ofReal (normalSlope K Λ) :=
  slab_two_le (strip_measurable (slabGradient_continuous D.T.pos
    (D.normalList_smooth σ θ c x₀ m v))) D.time fun _ ht =>
      D.normalList_gradient σ θ c x₀ hv hm ht

theorem lapsedList_slope : eLpNorm (slabGradient (D.lapsedList σ θ c x₀ m v)) 2 (slab S) ≤
    ENNReal.ofReal (normalSlope K Λ) + ENNReal.ofReal (K*(√(2*K)*K)) := by
  have hK : 0 ≤ K := zero_le_one.trans D.one
  let g := fun z => ‖slabGradient (D.normalList σ θ c x₀ m v) z‖
  let k := fun z => K * ‖slabGradient (D.faceLapse σ θ c) z‖
  have hg : AEStronglyMeasurable g (slab S) := (strip_measurable (slabGradient_continuous D.T.pos
    (D.normalList_smooth σ θ c x₀ m v))).norm
  have hk : AEStronglyMeasurable k (slab S) := (strip_measurable (slabGradient_continuous D.T.pos
    (D.faceLapse_smooth σ θ c))).norm.const_mul K
  have h : eLpNorm (slabGradient (D.lapsedList σ θ c x₀ m v)) 2 (slab S) ≤
      eLpNorm (g + k) 2 (slab S) := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [ae_strip (S := S)] with z hz
    have h₁ := gradient_smul_le (y := z.2)
      ((slice_smooth (D.faceLapse_smooth σ θ c) hz.1).differentiable (by simp) z.2)
      ((slice_smooth (D.normalList_smooth σ θ c x₀ m v) hz.1).differentiable (by simp) z.2)
    refine h₁.trans ((add_le_add ?_ ?_).trans (le_abs_self _))
    · exact mul_le_of_le_one_left (norm_nonneg _) (D.faceLapse_le σ θ c hz)
    · exact mul_le_mul_of_nonneg_right (D.normalList_le σ θ c x₀ hv hm hz.1 z.2) (norm_nonneg _)
  refine h.trans ((eLpNorm_add_le hg hk one_le_two).trans (add_le_add ?_ ?_))
  · rw [eLpNorm_norm]
    exact D.normalList_slope σ θ c x₀ hv hm
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := K) (g := slabGradient
      (D.faceLapse σ θ c)) (.of_forall fun z => ?_) 2).trans ?_
    · rw [Real.norm_of_nonneg (mul_nonneg hK (norm_nonneg _))]
    · rw [ENNReal.ofReal_mul hK]
      exact mul_le_mul_right (D.faceLapse_gradient σ θ c) _

omit hv hm in
private theorem plus {x y : ℝ≥0∞} {a b : ℝ} (hx : 0 ≤ a ∧ x ≤ ENNReal.ofReal a)
    (hy : 0 ≤ b ∧ y ≤ ENNReal.ofReal b) : 0 ≤ a+b ∧ x+y ≤ ENNReal.ofReal (a+b) :=
  ⟨add_nonneg hx.1 hy.1,(add_le_add hx.2 hy.2).trans_eq (ENNReal.ofReal_add hx.1 hy.1).symm⟩

/-- **Lemma** `st:fd115-3:normal-coefficients` for `S > 0`. The lists `g₁ = a = (ϑ_mW)_e` and
`g₂ = na` are smooth on the closed slab, vanish outside a fixed compact set of labels, and their
Euclidean energy, suprema, slab norms of the gradient and norms Q are bounded by a constant which
depends on K and Λ. -/
theorem normal_coefficients : ContDiffOn ℝ ∞ (D.normalList σ θ c x₀ m v) 𝓧 ∧
    ContDiffOn ℝ ∞ (D.lapsedList σ θ c x₀ m v) 𝓧 ∧
    (∃ O : Set R₂, IsCompact O ∧ ∀ z : ℝ × R₂, z.2 ∉ O →
      D.normalList σ θ c x₀ m v z = 0 ∧ D.lapsedList σ θ c x₀ m v z = 0) ∧
    energy S (D.normalList σ θ c x₀ m v) + eLpNorm (D.normalList σ θ c x₀ m v) ⊤ (slab S) +
      ((eLpNorm (D.normalList σ θ c x₀ m v) ⊤ (slab S) +
          eLpNorm (slabGradient (D.normalList σ θ c x₀ m v)) 2 (slab S) +
            Sharp.Q S (D.normalList σ θ c x₀ m v)) +
        (eLpNorm (D.lapsedList σ θ c x₀ m v) ⊤ (slab S) +
          eLpNorm (slabGradient (D.lapsedList σ θ c x₀ m v)) 2 (slab S) +
            Sharp.Q S (D.lapsedList σ θ c x₀ m v))) ≤ ENNReal.ofReal (normalConstant K Λ) := by
  refine ⟨D.normalList_smooth σ θ c x₀ m v,D.lapsedList_smooth σ θ c x₀ m v,
    ⟨_,(D.graph_cutoffs_face σ θ c x₀).compact m,fun z hz =>
      D.normalList_support σ θ c x₀ m v hz⟩,?_⟩
  have hG := (D.cutoff_bounds σ θ c x₀ m hm).1
  have hK : 0 ≤ K := zero_le_one.trans D.one
  have hs : 0 ≤ normalSlope K Λ := mul_nonneg (entryCost_nonneg hK hG 1) (add_nonneg hK hK)
  have hr : 0 ≤ √2*K := mul_nonneg (Real.sqrt_nonneg _) hK
  have ht : 0 ≤ K*√(graphConstant K Λ) := mul_nonneg hK (Real.sqrt_nonneg _)
  have hl : 0 ≤ K*(√(2*K)*K) := mul_nonneg hK (mul_nonneg (Real.sqrt_nonneg _) hK)
  have ha (t) (h : t ∈ Icc 0 S) (y : R₂) :
      ‖D.normalList σ θ c x₀ m v (t,y)‖ₑ ≤ ENNReal.ofReal K :=
    (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal
      (D.normalList_le σ θ c x₀ hv hm h y))
  have hb (t) (h : t ∈ Icc 0 S) (y : R₂) :
      ‖D.lapsedList σ θ c x₀ m v (t,y)‖ₑ ≤ ENNReal.ofReal K :=
    (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal
      (D.lapsedList_le σ θ c x₀ hv hm h y))
  have hE := energy_smooth_le D.T.pos D.time (D.normalList_smooth σ θ c x₀ m v)
    (fun t h => D.normalList_two σ θ c x₀ hv hm h)
    (fun t h => D.normalList_gradient σ θ c x₀ hv hm h)
    (D.normalList_rate_two σ θ c x₀ hv hm) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top
  have h₁ := plus (plus (plus ⟨hr,le_rfl⟩ ⟨hs,le_rfl⟩) ⟨ht,le_rfl⟩) (plus ⟨ht,le_rfl⟩ ⟨hs,le_rfl⟩)
  have h₂ := plus ⟨hs,le_rfl⟩ ⟨hl,le_rfl⟩
  exact (plus (plus ⟨h₁.1,hE.trans h₁.2⟩ ⟨hK,slab_top_le ha⟩)
    (plus (plus (plus ⟨hK,slab_top_le ha⟩ ⟨hs,D.normalList_slope σ θ c x₀ hv hm⟩)
      ⟨hK,ray_two_le D.time ha⟩) (plus (plus ⟨hK,slab_top_le hb⟩
        ⟨h₂.1,(D.lapsedList_slope σ θ c x₀ hv hm).trans h₂.2⟩) ⟨hK,ray_two_le D.time hb⟩))).2

end Bounds

end SlabData
end Curvature.Optical.Alignment
