import Curvature.Optical.FixedFace.Traces.Ordinary
import Curvature.Optical.SignedFaces.Energies
import Curvature.Optical.SignedFaces.Quintuple

/-!
# First energies, curvature primitive and section norms of a signed face

`st:fd149-2:first-energies`, `st:fd149-2:curvature-data` and `st:fd149-2:normal-trace`. The energies
are the weighted ones of the full angular chart, and every other transported chart gives the same
values. The primitive of `nρ` lives in one auxiliary chart. The ordinary incoming estimate in this
chart bounds the intrinsic section norms of the closed fields at every time, including the caps.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped Curvature.NormalFoliation ContDiff Distributions Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Heat.Plane (X)
open RaySup (Base strip)
open Sharp.Frame (SlabField)

/-- The bulk measure without the lapse is at most twice the weighted one. -/
theorem PlaneEnergy.unweighted_le {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ} (F : SlabField 0 r) :
    H.E₀ F ≤ ENNReal.ofReal √2 * H.E F := by
  have h₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal √2 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr one_le_two)
  have hr : (2:ℝ≥0∞) ^ (1/2 : ℝ≥0∞).toReal = ENNReal.ofReal √2 := by
    rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat,Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg zero_le_two (by norm_num),ENNReal.ofReal_ofNat]
  have h (f : Base → ℝ) : eLpNorm f 2 H.μ ≤ ENNReal.ofReal √2 * eLpNorm f 2 H.ν := by
    refine (eLpNorm_mono_measure f H.μ_le).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_zero two_ne_zero,hr,smul_eq_mul]
  have hc (a : ℝ≥0∞) : a ≤ ENNReal.ofReal √2 * a := le_mul_of_one_le_left' h₁
  change _ + _ + _ + _ + _ ≤ _ * (_ + _ + _ + _ + _)
  rw [mul_add,mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (h _) (h _)) (h _)) (hc _)) (hc _)

namespace FixedFace.Traces.Primitive

variable {s : ℝ} {f g : Base → ℝ}

/-- The primitive data depend only on the values of the source in the open cylinder. -/
def congr (D : Primitive s f) (h : ∀ z ∈ Ioo 0 s ×ˢ (univ : Set X), f z = g z) : Primitive s g where
  W := D.W
  path := D.path
  sections := D.sections
  G := D.G
  measurable := D.measurable
  E := D.E
  error := D.error
  half := D.half
  transport := D.transport
  split φ := by
    rw [← D.split φ]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · exact congrArg (φ z • ·) (h z (φ.tsupport_subset hz)).symm
    · change φ z • g z = φ z • f z
      rw [image_eq_zero_of_notMem_tsupport hz,zero_smul,zero_smul]

theorem congr_size (D : Primitive s f) (h : ∀ z ∈ Ioo 0 s ×ˢ (univ : Set X), f z = g z) :
    (D.congr h).size = D.size := rfl

open Sobolev (HasWeakDeriv) in
/-- The zero data for a source which vanishes almost everywhere. -/
def zero (h : ∀ᵐ z ∂volume.restrict (Ioo 0 s ×ˢ (univ : Set X)), f z = 0) : Primitive s f where
  W := 0
  path := 0
  sections := ⟨aestronglyMeasurable_const,aestronglyMeasurable_const,.of_forall fun _ => by
    rw [Pi.zero_apply,map_zero]
    exact Lp.coeFn_zero _ _ _⟩
  G := 0
  measurable := aestronglyMeasurable_const
  E := 0
  error := 0
  half := ⟨aestronglyMeasurable_const,aestronglyMeasurable_const,.of_forall fun _ => by
    rw [Pi.zero_apply,map_zero]
    exact Lp.coeFn_zero _ _ _⟩
  transport := ⟨locallyIntegrableOn_zero,locallyIntegrableOn_zero,fun φ => by simp⟩
  split φ := by
    have h' : ∀ᵐ z, z ∈ Ioo 0 s ×ˢ (univ : Set X) → f z = 0 :=
      (ae_restrict_iff' (measurableSet_Ioo.prod .univ)).mp h
    refine integral_congr_ae (h'.mono fun z hz => ?_)
    by_cases hm : z ∈ tsupport φ
    · change φ z • f z = φ z • ((0:ℝ) + 0)
      rw [hz (φ.tsupport_subset hm),add_zero]
    · change φ z • f z = φ z • ((0:ℝ) + 0)
      rw [image_eq_zero_of_notMem_tsupport hm,zero_smul,zero_smul]

private theorem tx_zero (q p : ℝ≥0∞) : Sharp.tx s q p (0 : Base → ℝ) = 0 := by
  have h : (fun t : ℝ => eLpNorm (fun x : X => (0 : Base → ℝ) (t,x)) p volume) = 0 :=
    funext fun _ => eLpNorm_zero (α := X) (ε := ℝ)
  rw [Sharp.tx,h]
  exact eLpNorm_zero

theorem zero_size (h : ∀ᵐ z ∂volume.restrict (Ioo 0 s ×ˢ (univ : Set X)), f z = 0) :
    (zero h).size = 0 := by
  change eLpNorm 0 2 _ + eLpNorm 0 2 _ + Sharp.tx s ⊤ 4 0 + eLpNorm 0 2 _ = 0
  rw [eLpNorm_zero,eLpNorm_zero,tx_zero,eLpNorm_zero]
  simp

end FixedFace.Traces.Primitive

namespace SignedFaces

open Angular (Space Sphere planeAt)
open FixedFace.Traces (Primitive ordinaryCost ordinaryCost_pos)
open Lapse (UniformProduct)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ : ℝ} {D : UniformProduct S Λ}

/-- An orthonormal basis of the plane at a direction. -/
def planeBasis (θ : Sphere) : OrthonormalBasis (Fin 2) ℝ (planeAt θ) :=
  (stdOrthonormalBasis ℝ (planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))

section Definitions

variable (W : SignedFaces D) (σ : Sign) (θ : Sphere)

/-- The energy `E(F)` with the bulk measure `n dt dA_t`, for the `i`-th field of the list
`χ, ζ, k_P, κ, κ̄, d, ν` on the face `U_σ(·,θ) = v`. -/
def firstEnergy (v : ℝ) (i : Fin 7) : ℝ≥0∞ :=
  let H := (FaceChart.angular W σ θ (planeBasis θ) v).traces le_rfl (by norm_num)
  H.plane.E (H.ordinary i).2

/-- **First energies on a full optical face.** -/
structure FirstEnergies (v h : ℝ) : Prop where
  range : h ∈ Icc (0:ℝ) 1
  energies : ∑ i, W.firstEnergy σ θ v i ≤ ENNReal.ofReal h
  incoming : eLpNorm (fun p => mvfderiv A (W.b σ θ) p (W.B σ θ p)) 2 (W.area σ θ v 0) ≤
    ENNReal.ofReal h

/-- The source `nρ` of the scalar primitive. -/
def source (p : D.times × Space) : ℝ := lapse A D.field (cutClock D.times) p * W.rho σ θ p

/-- **Curvature primitive in a transported chart.** One chart of the whole face with constant
`K`, the primitive of `nρ` in its labels and the bound for `q_b` on the initial cap. -/
structure CurvatureData (v K η : ℝ) where
  range : η ∈ Icc (0:ℝ) 1
  cap : eLpNorm (W.qb σ θ) 4 (W.area σ θ v 0) ≤ ENNReal.ofReal (K*η)
  chart : FaceChart W σ θ v K
  primitive : Primitive S fun z => W.source σ θ (chart.Φ z)
  size : primitive.size ≤ ENNReal.ofReal (K*η)

variable {W σ θ} in
/-- At `η = 0` the zero triple is a primitive whenever `nρ` vanishes almost everywhere. -/
def CurvatureData.zero {v K : ℝ} (C : FaceChart W σ θ v K)
    (h₀ : eLpNorm (W.qb σ θ) 4 (W.area σ θ v 0) = 0)
    (h : ∀ᵐ z ∂volume.restrict (Ioo 0 S ×ˢ (univ : Set X)), W.source σ θ (C.Φ z) = 0) :
    CurvatureData W σ θ v K 0 where
  range := ⟨le_rfl,zero_le_one⟩
  cap := h₀.trans_le zero_le
  chart := C
  primitive := .zero h
  size := (FixedFace.Traces.Primitive.zero_size h).trans_le zero_le

/-- The eight fields `θ, ∇_P b, V(b), χ, κ, d, k, a` of the section estimate, with full slots
for `k` and `a`. -/
def sectionSize : Fin 8 → D.times × Space → ℝ
  | 0 => fun p => W.size₂ σ θ p (W.bend σ θ p)
  | 1 => fun p => W.size₁ σ θ p (mvfderiv A (W.b σ θ) p)
  | 2 => fun p => mvfderiv A (W.b σ θ) p (W.V σ θ p)
  | 3 => fun p => W.size₂ σ θ p (W.chi σ θ p)
  | 4 => fun p => W.size₁ σ θ p (W.kappa σ θ p)
  | 5 => fun p => |W.d σ θ p|
  | 6 => D.secondSize
  | 7 => D.accelSize

end Definitions

/-- The constant `C_N(K)`, the ordinary constant at `K+2`. -/
def normalCost (K : ℝ) : ℝ := ordinaryCost (K+2)

variable {W : SignedFaces D} {σ : Sign} {θ : Sphere} {v K K' : ℝ}

namespace FaceChart

variable (C : FaceChart W σ θ v K) (hK : K ≤ K') (h₂ : 2 ≤ K')

theorem firstEnergy_eq (i : Fin 7) :
    W.firstEnergy σ θ v i = (C.traces hK h₂).plane.E ((C.traces hK h₂).ordinary i).2 :=
  energy_eq _ _ _ C hK h₂ i

theorem plane_area {t : ℝ} (ht : t ∈ Icc 0 S) :
    (C.slab.chart ht).plane.μ = (C.traces hK h₂).plane.area t := by
  have hg (y : X) : (C.slab.chart ht).plane.g y = ((C.traces hK h₂).plane.P t).g y := by
    have hz : ((t,y) : ℝ × X) ∈ strip S := ⟨ht,mem_univ y⟩
    rw [C.slab.chart_metric ht y,C.slab_metric hz]
    exact ((C.traces hK h₂).sections_eq ht y).symm
  have hρ : (C.slab.chart ht).plane.ρ = ((C.traces hK h₂).plane.P t).ρ := funext fun y =>
    congrArg (fun g : Chart.Form X => √(Matrix.of fun i j : Fin 2 =>
      g (Sobolev.axis i) (Sobolev.axis j)).det) (hg y)
  exact congrArg (fun ρ : X → ℝ =>
    (volume : Measure X).withDensity fun x => ENNReal.ofReal (ρ x)) hρ

/-- Section norms of a function on the slab in a transported chart. -/
theorem section_norm {t : ℝ} (ht : t ∈ Icc 0 S) (f : D.times × Space → ℝ) (p : ℝ≥0∞) :
    eLpNorm f p (W.area σ θ v t) =
      eLpNorm (fun y => f (C.Φ (t,y))) p ((C.traces hK h₂).plane.area t) := by
  rw [C.area_eq ht,C.slab.areaAt_eq ht,ShortNull.SurfaceChart.eLpNorm_area,C.plane_area hK h₂ ht]
  rfl

end FaceChart

private theorem further_continuous (i : Fin 7) (hi : i = 0 ∨ i = 2) :
    Continuous (W.furtherSize σ θ i) := by
  rcases hi with rfl | rfl
  · exact (Coarea.scalar_contMDiff (W.smooth_db σ θ (W.smooth_B σ θ))).continuous
  · exact (Coarea.scalar_contMDiff (W.smooth_db σ θ (W.smooth_L σ θ))).continuous

/-- `2V(b) = Lb - Bb`. -/
theorem normal_lapse (p : D.times × Space) : mvfderiv A (W.b σ θ) p (W.V σ θ p) =
    (1/2 : ℝ) * W.furtherSize σ θ 2 p - (1/2 : ℝ) * W.furtherSize σ θ 0 p := by
  have h₁ : W.furtherSize σ θ 2 p = mvfderiv A (W.b σ θ) p (D.unit p) +
      mvfderiv A (W.b σ θ) p (W.V σ θ p) := map_add _ _ _
  have h₂ : W.furtherSize σ θ 0 p = mvfderiv A (W.b σ θ) p (D.unit p) -
      mvfderiv A (W.b σ θ) p (W.V σ θ p) := map_sub _ _ _
  rw [h₁,h₂]
  ring

variable [MeasurableSpace (D.times × Space)] [BorelSpace (D.times × Space)] in
private theorem lapse_norm (μ : Measure (D.times × Space)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (W.sectionSize σ θ 2) p μ ≤
      eLpNorm (W.furtherSize σ θ 2) p μ + eLpNorm (W.furtherSize σ θ 0) p μ := by
  have hh (f : D.times × Space → ℝ) :
      eLpNorm (fun q => (1/2 : ℝ) * f q) p μ ≤ eLpNorm f p μ :=
    eLpNorm_mono fun q => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  have h₀ := (further_continuous (W := W) (σ := σ) (θ := θ) 0 (.inl rfl)).const_mul (1/2 : ℝ)
  have h₂ := (further_continuous (W := W) (σ := σ) (θ := θ) 2 (.inr rfl)).const_mul (1/2 : ℝ)
  have he : W.sectionSize σ θ 2 = (fun q => (1/2 : ℝ) * W.furtherSize σ θ 2 q) -
      fun q => (1/2 : ℝ) * W.furtherSize σ θ 0 q := funext normal_lapse
  rw [he]
  exact (eLpNorm_sub_le h₂.aestronglyMeasurable h₀.aestronglyMeasurable hp).trans
    (add_le_add (hh _) (hh _))

theorem normalCost_pos (hK : 1 ≤ K) : 0 < normalCost K := ordinaryCost_pos (by linarith)

/-- **Signed faces and the ordinary incoming estimate.** The eight fields in `L²` and `L⁴` of every
section, including the two caps. -/
theorem normal_trace {h η : ℝ} (hF : W.FirstEnergies σ θ v h) (C : W.CurvatureData σ θ v K η)
    {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∑ i, eLpNorm (W.sectionSize σ θ i) p (W.area σ θ v t) ≤
      ENNReal.ofReal (normalCost K * (h+η)) := by
  have hK := C.chart.one_le
  have hK' : K ≤ K+2 := by linarith
  have h₂ : 2 ≤ K+2 := by linarith
  let H := C.chart.traces hK' h₂
  let ζ := max h η
  have hh : h ≤ ζ := le_max_left _ _
  have hη : η ≤ ζ := le_max_right _ _
  have hζ : ζ ∈ Icc (0:ℝ) 1 := ⟨hF.range.1.trans hh,max_le hF.range.2 C.range.2⟩
  have hs : √2 ≤ 2 := (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 2^2)).trans_eq
    (Real.sqrt_sq zero_le_two)
  have hE : ∑ i, H.plane.E₀ (H.ordinary i).2 ≤ ENNReal.ofReal ((K+2)*ζ) := by
    calc ∑ i, H.plane.E₀ (H.ordinary i).2
        ≤ ∑ i, ENNReal.ofReal √2 * W.firstEnergy σ θ v i := Finset.sum_le_sum fun i _ => by
          rw [C.chart.firstEnergy_eq hK' h₂ i]
          exact H.plane.unweighted_le _
      _ = ENNReal.ofReal √2 * ∑ i, W.firstEnergy σ θ v i := (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal √2 * ENNReal.ofReal h := mul_le_mul_right hF.energies _
      _ = ENNReal.ofReal (√2 * h) := (ENNReal.ofReal_mul (Real.sqrt_nonneg 2)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul (hs.trans h₂) hh hF.range.1 (by linarith))
  have h₀ : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr D.length.le
  have hz {t : ℝ} (ht : t ∈ Icc 0 S) (y : X) : ((t,y) : ℝ × X) ∈ strip S := ⟨ht,mem_univ y⟩
  have hc : eLpNorm (fun y => H.read (act H.optical.B H.optical.b) (0,y)) 2 (H.plane.area 0) +
      eLpNorm (fun y => H.read H.optical.qb (0,y)) 4 (H.plane.area 0) ≤
        ENNReal.ofReal ((K+2)*ζ) := by
    have h₁ : (fun y => H.read (act H.optical.B H.optical.b) (0,y)) =
        fun y => W.furtherSize σ θ 0 (C.chart.Φ (0,y)) :=
      funext fun y => C.chart.read_Bb hK' h₂ (hz h₀ y)
    have h₂' : (fun y => H.read H.optical.qb (0,y)) = fun y => W.qb σ θ (C.chart.Φ (0,y)) :=
      funext fun y => C.chart.read_qb hK' h₂ (hz h₀ y)
    rw [h₁,h₂',← C.chart.section_norm hK' h₂ h₀,← C.chart.section_norm hK' h₂ h₀]
    refine (add_le_add hF.incoming C.cap).trans ?_
    rw [← ENNReal.ofReal_add hF.range.1 (mul_nonneg (by linarith) C.range.1)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left hη (by linarith : (0:ℝ) ≤ K),hζ.1]
  have hr (z : ℝ × X) (hz : z ∈ Ioo 0 S ×ˢ (univ : Set X)) :
      W.source σ θ (C.chart.Φ z) = H.rhoN z :=
    (FaceChart.read_rho W σ θ C.chart hK' h₂ (FixedFace.Traces.openStrip_sub hz)).symm
  have hP : (C.primitive.congr hr).size ≤ ENNReal.ofReal ((K+2)*ζ) :=
    C.size.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hK' hη C.range.1 (by linarith)))
  have hb := H.ordinary_section hζ hE hc (C.primitive.congr hr) hP ht
  let a (i : Fin 7) := eLpNorm (W.ordinarySize σ θ i) p (W.area σ θ v t)
  let b (i : Fin 7) := eLpNorm (W.furtherSize σ θ i) p (W.area σ θ v t)
  have ha (i : Fin 7) (q : ℝ≥0∞) : eLpNorm (W.ordinarySize σ θ i) q (W.area σ θ v t) =
      eLpNorm (fun y => H.plane.length (H.ordinary i).2 (t,y)) q (H.plane.area t) := by
    rw [C.chart.section_norm hK' h₂ ht]
    exact congrArg (fun f => eLpNorm f q _)
      (funext fun y => (C.chart.ordinary_length hK' h₂ i (hz ht y)).symm)
  have hb' (i : Fin 7) (q : ℝ≥0∞) : eLpNorm (W.furtherSize σ θ i) q (W.area σ θ v t) =
      eLpNorm (fun y => H.further i (t,y)) q (H.plane.area t) := by
    rw [C.chart.section_norm hK' h₂ ht]
    exact congrArg (fun f => eLpNorm f q _)
      (funext fun y => (C.chart.further_value hK' h₂ i (hz ht y)).symm)
  have hs : ∑ i, a i + ∑ i, b i ≤ ENNReal.ofReal (ordinaryCost (K+2) * ζ) := by
    refine le_trans (add_le_add (Finset.sum_le_sum fun i _ => ?_)
      (Finset.sum_le_sum fun i _ => ?_)) hb
    · change eLpNorm _ p _ ≤ _
      rw [ha i p]
      rcases hp with rfl | rfl
      exacts [le_self_add,le_add_self]
    · change eLpNorm _ p _ ≤ _
      rw [hb' i p]
      rcases hp with rfl | rfl
      exacts [le_self_add,le_add_self]
  have hp' : 1 ≤ p := by
    rcases hp with rfl | rfl
    exacts [one_le_two,by norm_num]
  have hl : eLpNorm (W.sectionSize σ θ 2) p (W.area σ θ v t) ≤ b 2 + b 0 := lapse_norm _ hp'
  have he : ∑ i, eLpNorm (W.sectionSize σ θ i) p (W.area σ θ v t) ≤ ∑ i, a i + ∑ i, b i := by
    rw [Fin.sum_univ_eight,Fin.sum_univ_seven,Fin.sum_univ_seven]
    calc _ = b 5 + b 1 + eLpNorm (W.sectionSize σ θ 2) p (W.area σ θ v t) + a 0 + a 3 + a 5 +
          b 3 + b 4 := rfl
      _ ≤ b 5 + b 1 + (b 2 + b 0) + a 0 + a 3 + a 5 + b 3 + b 4 := by gcongr
      _ ≤ b 5 + b 1 + (b 2 + b 0) + a 0 + a 3 + a 5 + b 3 + b 4 + (a 1 + a 2 + a 4 + a 6 + b 6) :=
        le_self_add
      _ = _ := by ring
  refine he.trans (hs.trans (ENNReal.ofReal_le_ofReal ?_))
  have hm : ζ ≤ h+η := max_le (by linarith [C.range.1]) (by linarith [hF.range.1])
  exact mul_le_mul_of_nonneg_left hm (normalCost_pos hK).le

end SignedFaces
end Curvature.Optical
