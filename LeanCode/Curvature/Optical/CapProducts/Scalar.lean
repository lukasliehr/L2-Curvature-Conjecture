import Curvature.Optical.CapProducts.Coarea
import Curvature.Optical.CapProducts.PhaseJets

/-!
# Scalar multipliers on the angular disk

Lemma `st:fd136-4:absorption`. An amplitude with four bounded partials `∂₁^i∂₂^j`, `i,j ≤ 1`, in the
chordal disk of radius `2δ` defines an operator from `L²(D)` to `L²(dμ_t)` with a constant which
depends only on the quantitative choices. This is the narrow cap estimate for the phase at time t,
whose affine part is `x·ω`, and the slice volume is at most `Λ_g^{3/2}dx`.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology Real
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open Buffer Buffer.FixedData
open Initial (NarrowCap.Scales NarrowCap.transform NarrowCap.band NarrowCap.coordinates)
open Initial.CapArea (Frame Plane disk chart)
open Initial.Differentiate (unit normalization)
open Initial.Rectangular (Point)
open PhaseSlab (sliceVolume)
open Sobolev (axis)

/-! ### Partials on the disk -/

/-- A continuous function on the closed unit disk which is bounded by A. -/
def DiskControlled (A : ℝ) (f : Plane → ℂ) : Prop :=
  ContinuousOn f (Metric.closedBall 0 1) ∧ ∀ z ∈ Metric.closedBall (0:Plane) 1, ‖f z‖ ≤ A

/-- The four partials `∂₁^i∂₂^j f`, `i,j ≤ 1`. They exist on the open unit disk, extend continuously
to the closed disk, with the given values at order zero, and are bounded by A. -/
structure DiskBounds (A : ℝ) (f : Plane → ℂ) where
  z₁ : Plane → ℂ
  z₂ : Plane → ℂ
  z₁z₂ : Plane → ℂ
  dz₁ : ∀ z ∈ Metric.ball (0:Plane) 1, HasDerivAt (fun s : ℝ => f (z + s • axis 0)) (z₁ z) 0
  dz₂ : ∀ z ∈ Metric.ball (0:Plane) 1, HasDerivAt (fun s : ℝ => f (z + s • axis 1)) (z₂ z) 0
  dz₁z₂ : ∀ z ∈ Metric.ball (0:Plane) 1, HasDerivAt (fun s : ℝ => z₂ (z + s • axis 0)) (z₁z₂ z) 0
  value : DiskControlled A f
  bz₁ : DiskControlled A z₁
  bz₂ : DiskControlled A z₂
  bz₁z₂ : DiskControlled A z₁z₂

/-- The amplitude on a rectangle which does not depend on the radial variable. -/
def DiskBounds.rectangular {A : ℝ} (hA : 0 ≤ A) {f : Plane → ℂ} (d : DiskBounds A f) (l L : ℝ) :
    Initial.Rectangular.Bounds l L 1 A fun u : Point => f u.2 := by
  have h0 (g : Plane → ℂ) : Initial.Rectangular.Partial l L 1 0 (fun u : Point => g u.2)
      fun _ => 0 := fun u _ => by
    refine (hasDerivAt_const (0:ℝ) (g u.2)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    change g (u.2 + s • (0:Plane)) = g u.2
    rw [smul_zero,add_zero]
  have hz : Initial.Rectangular.Controlled l L 1 A fun _ => 0 :=
    ⟨continuousOn_const,fun _ _ => norm_zero.trans_le hA⟩
  have hc {g : Plane → ℂ} (hg : DiskControlled A g) :
      Initial.Rectangular.Controlled l L 1 A fun u : Point => g u.2 :=
    ⟨hg.1.comp continuousOn_snd fun _ hu => hu.2,fun u hu => hg.2 u.2 hu.2⟩
  exact {
    r := fun _ => 0
    z₁ := fun u => d.z₁ u.2
    z₂ := fun u => d.z₂ u.2
    rz₁ := fun _ => 0
    rz₂ := fun _ => 0
    z₁z₂ := fun u => d.z₁z₂ u.2
    rz₁z₂ := fun _ => 0
    dr := h0 f
    dz₁ := fun u hu => d.dz₁ u.2 hu.2
    dz₂ := fun u hu => d.dz₂ u.2 hu.2
    drz₁ := h0 d.z₁
    drz₂ := h0 d.z₂
    dz₁z₂ := fun u hu => d.dz₁z₂ u.2 hu.2
    drz₁z₂ := h0 d.z₁z₂
    value := hc d.value
    br := hz
    bz₁ := hc d.bz₁
    bz₂ := hc d.bz₂
    brz₁ := hz
    brz₂ := hz
    bz₁z₂ := hc d.bz₁z₂
    brz₁z₂ := hz }

/-! ### The cap in the chordal disk -/

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) (b : Frame D.ν)

theorem width_pos : 0 < 2*D.δ := mul_pos two_pos D.spectral.δ_mem.1

/-- The scale `Λ = 2^j` and the width `h = 2δ ≤ Λ^{-1/2}` of the narrow cap. -/
theorem cap_scales : NarrowCap.Scales 2 1 (2^D.j) (2*D.δ) where
  ratio := le_rfl
  radius := le_rfl
  frequency := one_le_pow₀ one_le_two
  width := width_pos D
  narrow := by
    have h1 : (0:ℝ) ≤ (2^D.j:ℝ)^(-1/2:ℝ) := Real.rpow_nonneg (by positivity) _
    rw [D.δ_eq,← mul_assoc]
    refine mul_le_of_le_one_left h1 ?_
    linarith [D.cs_le.1]
  disk := by
    have := D.spectral.δ_mem.2
    change D.δ ≤ 1/2 at this
    linarith [Real.pi_gt_three]

theorem chart_antipode {θ : Sphere} (hθ : ‖(θ:Space) - D.ν‖ ≤ D.δ) : θ ≠ -D.ν := by
  rintro rfl
  have h1 : ‖((-D.ν : Sphere):Space) - D.ν‖ = 2 := by
    rw [← dist_eq_norm]
    exact Initial.CapArea.dist_antipode (ν := D.ν)
  have h2 := D.spectral.δ_mem.2
  change D.δ ≤ 1/2 at h2
  linarith

/-- The disk coordinate of a point of the cap has length at most `1/2`. -/
theorem cap_point {θ : Sphere} (hθ : θ ∈ D.cap) :
    ‖(2*D.δ)⁻¹ • Initial.CapArea.inverse b θ.val‖ ≤ 1/2 ∧
      chart b ((2*D.δ) • ((2*D.δ)⁻¹ • Initial.CapArea.inverse b θ.val)) = θ := by
  have h1 := D.mem_cap.mp hθ
  have hn := chart_antipode D h1
  have hh := width_pos D
  have h2 := Initial.CapArea.right_inv b hn
  have h3 := Initial.CapArea.chart_radius b (Initial.CapArea.inverse_mem b hn)
  rw [h2] at h3
  refine ⟨?_,by rw [smul_inv_smul₀ hh.ne',h2]⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,inv_mul_le_iff₀ hh,← h3]
  linarith

theorem sector_band : D.sector ⊆ NarrowCap.band b 2 (2^D.j) (2*D.δ) 1 := fun ξ hξ => by
  obtain ⟨h1,h2⟩ := D.mem_sector.mp hξ
  refine (Initial.NarrowCap.mem_band b (cap_scales D)).mpr ⟨h1,?_⟩
  have h3 := D.mem_cap.mp h2
  have h4 := width_pos D
  change dist (unit ξ).val D.ν.val ≤ _
  rw [dist_eq_norm]
  linarith

/-! ### The estimate -/

variable {a : ℝ × Space → Sphere → ℂ} {A t : ℝ}

/-- The amplitude is bounded by A on the cap. -/
theorem scalar_amplitude (hm : Measurable fun z : ↥(region S) × Sphere => a z.1 z.2)
    (hd : ∀ p ∈ region S, Nonempty (DiskBounds A fun z => a p (chart b ((2*D.δ) • z)))) :
    D.Amplitude a ∧ ∀ p ∈ region S, ∀ θ ∈ D.cap, ‖a p θ‖ ≤ A := by
  have h1 : ∀ p ∈ region S, ∀ θ ∈ D.cap, ‖a p θ‖ ≤ A := fun p hp θ hθ => by
    obtain ⟨d⟩ := hd p hp
    obtain ⟨h2,h3⟩ := cap_point D b hθ
    have h4 := d.value.2 _ (mem_closedBall_zero_iff.mpr (h2.trans (by norm_num)))
    beta_reduce at h4
    rwa [h3] at h4
  refine ⟨⟨?_,fun p hp => ⟨A,h1 p hp⟩⟩,h1⟩
  exact (hm.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd) :
    Measurable fun z : ↥(region S) × D.cap => (z.1,(z.2:Sphere)))).stronglyMeasurable

theorem normalization_pos : 0 < normalization := Real.rpow_pos_of_pos (by positivity) _

/-- The integral `A_a g` is the integral over the narrow cap without its Fourier factor. -/
theorem op_transform (hG : D.Amplitude a) (g : D.Data) (ht : t ∈ Icc 0 S) (x : Space) :
    D.op a g (t,x) = (normalization⁻¹ : ℝ) • NarrowCap.transform b 2 (2^D.j) (2*D.δ) 1
      (NormalData.slice D.u t) (fun x u => a (t,x) (chart b ((2*D.δ) • u.2))) g.val x := by
  obtain ⟨f,H⟩ := D.spectral.exists_representative g
  have hc := (Initial.NarrowCap.band_compact b (cap_scales D)).measurableSet
  rw [(D.op_eq hG H (p := (t,x)) ⟨ht,mem_univ x⟩).2,NarrowCap.transform,smul_smul,
    inv_mul_cancel₀ normalization_pos.ne',one_smul,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hc (sector_band D b) fun ξ hξ => by
      rw [H.off ξ hξ.2,mul_zero,zero_smul]]
  refine setIntegral_congr_ae hc ?_
  filter_upwards [H.ae_eq] with ξ h1 _
  by_cases hξ : ξ ∈ D.sector
  · have h2 := (cap_point D b (D.mem_sector.mp hξ).2).2
    change _ = Initial.PhaseExponential.e (‖ξ‖ * D.u (t,x,unit ξ)) *
      a (t,x) (chart b ((2*D.δ) • ((2*D.δ)⁻¹ • Initial.CapArea.inverse b (unit ξ).val))) * _
    rw [h2,← h1,Initial.PhaseExponential.e,mul_comm Complex.I,smul_eq_mul]
    ring
  · rw [← h1,H.off ξ hξ,mul_zero,zero_smul,mul_zero]

/-- The slice volume is at most `Λ_g^{3/2}dx`. -/
theorem slice_volume_le {Λ : ℝ} (B : BufferSlab S Λ) (ht : t ∈ Icc 0 S) :
    sliceVolume B.slab t ≤ ENNReal.ofReal (Λ^(3/2:ℝ)) • volume := by
  have hg := B.slab.riemannian t ht
  have h1 : sliceVolume B.slab t = CoordinateDensity.measure (B.slab.h t) :=
    (PhaseSlab.sliceVolume_eq B.slab (CoordinateDensity.basis 3) ht).trans
      (CoordinateDensity.volume_eq hg)
  have h2 := CoordinateDensity.measure_le hg.symm B.one_le_Λ
    (fun x v => ⟨B.lower t ht x v,B.upper t ht x v⟩)
  have h3 : (((3:ℕ):ℝ)/2) = 3/2 := by norm_num
  rwa [← h1,h3] at h2

/-- The constant of the narrow cap estimate for the choices q. -/
def narrowConst (q : FixedChoices) : ℝ :=
  Initial.NarrowCap.constant 2 1 (2*(q.I₀ + 2^2 + √q.Λ)) ((2*√q.Λ)⁻¹^3)

/-- The constant `C₁`, which depends only on the choices. -/
def scalarConst (q : FixedChoices) : ℝ :=
  max 1 (√(q.Λ^(3/2:ℝ)) * (normalization⁻¹ * narrowConst q))

theorem one_le_scalarConst (q : FixedChoices) : 1 ≤ scalarConst q := le_max_left _ _

/-- Lemma `st:fd136-4:absorption`, for a fixed constant and any orthonormal frame of the centre. -/
theorem scalar_bound (hA : 0 ≤ A) (hm : Measurable fun z : ↥(region S) × Sphere => a z.1 z.2)
    (hd : ∀ p ∈ region S, Nonempty (DiskBounds A fun z => a p (chart b ((2*D.δ) • z))))
    (g : D.Data) (ht : t ∈ Icc 0 S) :
    D.sliceNorm t (fun p => ‖D.op a g p‖ₑ) ≤ ENNReal.ofReal (scalarConst q * A) * ‖g‖ₑ := by
  have hΛ : 0 < q.Λ := D.Λ_pos
  have hI : 0 ≤ q.I₀ := D.aligned.nonneg
  have hC : 0 ≤ 2*(q.I₀ + 2^2 + √q.Λ) := by positivity
  have hJ : 0 < (2*√q.Λ)⁻¹^3 := by
    have := Real.sqrt_pos.mpr hΛ
    positivity
  have hK : 0 < narrowConst q :=
    Initial.NarrowCap.constant_pos le_rfl le_rfl hC hJ
  have hN := inv_pos.mpr normalization_pos
  have hG := (scalar_amplitude D b hm hd).1
  let a' : Initial.NarrowCap.Amplitude := fun x u => a (t,x) (chart b ((2*D.δ) • u.2))
  have ha : Initial.NarrowCap.Admissible 2 1 (2*(q.I₀ + 2^2 + √q.Λ)) A
      (NormalData.slice D.u t) a' := by
    refine ⟨hA,?_,fun x => ?_,fun x _ => affine_bound D.charts D.aligned ht x⟩
    · have h1 : Measurable fun z : Space × Initial.NarrowCap.domain 2 1 =>
          ((⟨(t,z.1),ht,mem_univ _⟩ : ↥(region S)),chart b ((2*D.δ) • (z.2:Point).2)) := by
        refine Measurable.prodMk (Measurable.subtype_mk (measurable_const.prodMk measurable_fst)) ?_
        exact (Initial.NarrowCap.chart_measurable b).comp
          ((measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)).const_smul (2*D.δ))
      exact hm.comp h1
    · obtain ⟨d⟩ := hd (t,x) ⟨ht,mem_univ x⟩
      exact ⟨d.rectangular hA _ _⟩
  have h1 := Initial.NarrowCap.estimate b (cap_scales D) (slice_smooth D.toBufferSlab ht)
    (label_center D.charts ht D.ν) hJ hC ha g.val
  have h2 : (fun x => D.op a g (t,x)) = (normalization⁻¹ : ℝ) • NarrowCap.transform b 2 (2^D.j)
      (2*D.δ) 1 (NormalData.slice D.u t) a' g.val :=
    funext fun x => op_transform D b hG g ht x
  have h3 : D.sliceNorm t (fun p => ‖D.op a g p‖ₑ) ≤ ENNReal.ofReal √(q.Λ^(3/2:ℝ)) *
      eLpNorm (fun x => D.op a g (t,x)) 2 volume := by
    refine (eLpNorm_mono_measure _ (slice_volume_le D.toBufferSlab ht)).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top,smul_eq_mul,eLpNorm_enorm,
      Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    norm_num
  refine h3.trans ?_
  rw [h2,eLpNorm_const_smul,Real.enorm_of_nonneg hN.le]
  have hg : ‖g‖ₑ = ENNReal.ofReal ‖(g.val : Lp ℂ 2 (volume : Measure Space))‖ :=
    (ofReal_norm g).symm
  calc _ ≤ ENNReal.ofReal √(q.Λ^(3/2:ℝ)) * (ENNReal.ofReal normalization⁻¹ *
        ENNReal.ofReal (narrowConst q * A * ‖g.val‖)) :=
        mul_le_mul_right (mul_le_mul_right h1 _) _
    _ = ENNReal.ofReal (√(q.Λ^(3/2:ℝ)) * (normalization⁻¹ * narrowConst q) * A) * ‖g‖ₑ := by
        rw [hg,← ENNReal.ofReal_mul hN.le,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)) _

/-- Lemma `st:fd136-4:absorption`. The constant is chosen after the quantitative choices and before
the slab, the cap, the frame of the centre, the amplitude and the datum. -/
theorem scalar_cap (q : FixedChoices) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ {S η : ℝ} (D : FixedData q S η)
    (b : Frame D.ν) {A : ℝ} {a : ℝ × Space → Sphere → ℂ}, 0 ≤ A →
    Measurable (fun z : ↥(region S) × Sphere => a z.1 z.2) →
    (∀ p ∈ region S, Nonempty (DiskBounds A fun z => a p (chart b ((2*D.δ) • z)))) →
    D.Amplitude a ∧ ∀ (g : D.Data), ∀ t ∈ Icc 0 S,
      D.sliceNorm t (fun p => ‖D.op a g p‖ₑ) ≤ ENNReal.ofReal (C₁*A) * ‖g‖ₑ :=
  ⟨scalarConst q,one_le_scalarConst q,fun D b _ _ hA hm hd =>
    ⟨(scalar_amplitude D b hm hd).1,fun g _ ht => scalar_bound D b hA hm hd g ht⟩⟩

end Curvature.Optical.CapProducts
