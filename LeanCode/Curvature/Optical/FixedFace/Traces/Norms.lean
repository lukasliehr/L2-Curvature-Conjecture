import Curvature.Optical.FixedFace.Traces.First

/-!
# Trace sizes of scalar magnitudes

For `st:a19-ordinary-incoming:estimates`. One extended size collects the mixed ray norms, the
planar `L²_tL⁸_y` norm, the bulk quartic norm and the section suprema over the closed time
interval. It is monotone under pointwise bounds on the closed cylinder and subadditive for
continuous functions. For the magnitude of a smooth tensor it is bounded by the weighted energy.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

open Sharp (X time slab tx)
open Sharp.Frame (SlabField Smooth)
open RaySup (Base strip maximum)

variable {K S : ℝ} (P : PlaneEnergy K S) {f g : Base → ℝ} {c : ℝ}

/-- The supremum over every time in `[0,S]` of the sum of the section norms in `dA_t`. -/
def sect (f : Base → ℝ) : ℝ≥0∞ := ⨆ t ∈ Icc 0 S,
  (eLpNorm (fun x => f (t,x)) 2 (P.area t) + eLpNorm (fun x => f (t,x)) 4 (P.area t))

theorem sect_ge {t : ℝ} (ht : t ∈ Icc 0 S) (f : Base → ℝ) :
    eLpNorm (fun x => f (t,x)) 2 (P.area t) + eLpNorm (fun x => f (t,x)) 4 (P.area t) ≤
      sect P f :=
  le_iSup₂_of_le (f := fun t (_ : t ∈ Icc 0 S) =>
    eLpNorm (fun x => f (t,x)) 2 (P.area t) + eLpNorm (fun x => f (t,x)) 4 (P.area t))
      t ht le_rfl

/-- The norms controlled by the first energy traces. -/
def traceSize (f : Base → ℝ) : ℝ≥0∞ :=
  eLpNorm (maximum S f) 2 volume + eLpNorm (maximum S f) 4 volume + tx S 2 8 f +
    eLpNorm f 4 P.μ + sect P f

theorem trace_energy {r : ℕ} {F : SlabField 0 r} (hF : Smooth S F) :
    traceSize P (P.length F) ≤ ENNReal.ofReal (traceCost K) * P.E₀ F := by
  have h : maximum S (P.length F) = P.ray F := funext fun x =>
    iSup_congr fun _ => iSup_congr fun _ => Real.enorm_of_nonneg (Real.sqrt_nonneg _)
  rw [traceSize,h]
  exact first_traces P hF

theorem ae_strip : ∀ᵐ z ∂slab S, z ∈ strip S := by
  rw [Sharp.slab_closed]
  exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)

theorem ae_strip_area : ∀ᵐ z ∂P.μ, z ∈ strip S :=
  (withDensity_absolutelyContinuous _ _).ae_le ae_strip

theorem ae_time : ∀ᵐ t ∂time S, t ∈ Icc 0 S := ae_restrict_mem measurableSet_Icc

theorem strip_measurable (hf : ContinuousOn f (strip S)) : AEStronglyMeasurable f P.μ :=
  (RaySup.measurable hf).mono_ac (withDensity_absolutelyContinuous _ _)

section Mono

variable (hf : ContinuousOn f (strip S)) (h : ∀ z ∈ strip S, |g z| ≤ c * |f z|)
include h

private theorem enorm_mul {z : Base} (hz : z ∈ strip S) :
    ‖g z‖ₑ ≤ ENNReal.ofReal c * ‖f z‖ₑ := by
  by_cases hc : 0 ≤ c
  · rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h z hz)
  · have h0 : |g z| = 0 := le_antisymm ((h z hz).trans
      (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hc).le (abs_nonneg _))) (abs_nonneg _)
    rw [abs_eq_zero.mp h0,enorm_zero]
    exact zero_le

theorem maximum_mono (x : X) : maximum S g x ≤ ENNReal.ofReal c * maximum S f x :=
  iSup₂_le fun _ ht => (enorm_mul h ⟨ht,mem_univ _⟩).trans
    (mul_le_mul_right (RaySup.maximum_ge ht x f) _)

include hf

include P in
theorem ray_mono (p : ℝ≥0∞) : eLpNorm (maximum S g) p volume ≤
    ENNReal.ofReal c * eLpNorm (maximum S f) p volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (RaySup.maximum_measurable P.time.1 hf).aestronglyMeasurable
    (.of_forall fun x => maximum_mono h x)

theorem tx_mono (q p : ℝ≥0∞) : tx S q p g ≤ ENNReal.ofReal c * tx S q p f :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q
    (sections_measurable (RaySup.measurable hf) p).aestronglyMeasurable
    (ae_time.mono fun _ ht => eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
      (RaySup.slice hf ht).aestronglyMeasurable
      (.of_forall fun _ => enorm_mul h ⟨ht,mem_univ _⟩))

theorem bulk_mono (p : ℝ≥0∞) : eLpNorm g p P.μ ≤ ENNReal.ofReal c * eLpNorm f p P.μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (strip_measurable P hf)
    ((ae_strip_area P).mono fun _ hz => enorm_mul h hz)

theorem sect_mono : sect P g ≤ ENNReal.ofReal c * sect P f := by
  refine iSup₂_le fun t ht => ?_
  have hs (p : ℝ≥0∞) : eLpNorm (fun x => g (t,x)) p (P.area t) ≤
      ENNReal.ofReal c * eLpNorm (fun x => f (t,x)) p (P.area t) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (RaySup.slice hf ht).aestronglyMeasurable
      (.of_forall fun _ => enorm_mul h ⟨ht,mem_univ _⟩)
  refine (add_le_add (hs 2) (hs 4)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_right (sect_ge P ht f) _

/-- Pointwise bounds on the closed cylinder compare the trace sizes. -/
theorem trace_mono : traceSize P g ≤ ENNReal.ofReal c * traceSize P f := by
  rw [traceSize,traceSize,mul_add,mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (ray_mono P hf h 2) (ray_mono P hf h 4))
    (tx_mono hf h 2 8)) (bulk_mono P hf h 4)) (sect_mono P hf h)

end Mono

section Sum

variable {ι : Type*} [Fintype ι] {u : ι → Base → ℝ}

private theorem enorm_total (z : Base) : ‖∑ i, u i z‖ₑ ≤ ∑ i, ‖u i z‖ₑ := enorm_sum_le _ _

theorem maximum_sum (x : X) : maximum S (fun z => ∑ i, u i z) x ≤ ∑ i, maximum S (u i) x :=
  iSup₂_le fun _ ht => (enorm_total _).trans
    (Finset.sum_le_sum fun i _ => RaySup.maximum_ge ht x (u i))

variable (hu : ∀ i, ContinuousOn (u i) (strip S))
include hu

/-- The trace size is subadditive over finite families of continuous functions. -/
theorem trace_sum : traceSize P (fun z => ∑ i, u i z) ≤ ∑ i, traceSize P (u i) := by
  have hr (p : ℝ≥0∞) (hp : 1 ≤ p) : eLpNorm (maximum S fun z => ∑ i, u i z) p volume ≤
      ∑ i, eLpNorm (maximum S (u i)) p volume := by
    refine (eLpNorm_mono_enorm (g := ∑ i, maximum S (u i)) fun x => ?_).trans
      (eLpNorm_sum_le (fun i _ =>
        (RaySup.maximum_measurable P.time.1 (hu i)).aestronglyMeasurable) hp)
    rw [enorm_eq_self,enorm_eq_self,Finset.sum_apply]
    exact maximum_sum x
  have hl (t : ℝ) (ht : t ∈ Icc 0 S) (m : Measure X) (p : ℝ≥0∞) (hp : 1 ≤ p) :
      eLpNorm (fun x => ∑ i, u i (t,x)) p m ≤ ∑ i, eLpNorm (fun x => u i (t,x)) p m := by
    have h := eLpNorm_sum_le (s := Finset.univ) (f := fun i x => u i (t,x)) (μ := m)
      (fun i _ => (RaySup.slice (hu i) ht).aestronglyMeasurable) hp
    rwa [show (∑ i, fun x => u i (t,x)) = fun x => ∑ i, u i (t,x) from
      funext fun x => Finset.sum_apply _ _ _] at h
  have ht : tx S 2 8 (fun z => ∑ i, u i z) ≤ ∑ i, tx S 2 8 (u i) := by
    refine (eLpNorm_mono_enorm_ae (g := ∑ i, fun t => eLpNorm (fun x => u i (t,x)) 8 volume)
      (ae_time.mono fun t ht => ?_)).trans (eLpNorm_sum_le (fun i _ =>
        (sections_measurable (RaySup.measurable (hu i)) 8).aestronglyMeasurable) one_le_two)
    rw [enorm_eq_self,enorm_eq_self,Finset.sum_apply]
    exact hl t ht volume 8 (by norm_num)
  have hb : eLpNorm (fun z => ∑ i, u i z) 4 P.μ ≤ ∑ i, eLpNorm (u i) 4 P.μ := by
    have h := eLpNorm_sum_le (s := Finset.univ) (f := u) (μ := P.μ) (p := 4)
      (fun i _ => strip_measurable P (hu i)) (by norm_num)
    rwa [show (∑ i, u i) = fun z => ∑ i, u i z from funext fun x => Finset.sum_apply _ _ _] at h
  have hs : sect P (fun z => ∑ i, u i z) ≤ ∑ i, sect P (u i) := by
    refine iSup₂_le fun t ht => (add_le_add (hl t ht _ 2 one_le_two)
      (hl t ht _ 4 (by norm_num))).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => sect_ge P ht (u i)
  simp only [traceSize,Finset.sum_add_distrib]
  exact add_le_add (add_le_add (add_le_add (add_le_add (hr 2 one_le_two) (hr 4 (by norm_num)))
    ht) hb) hs

end Sum

/-! ### Squares and the bulk norm of a section bound -/

theorem square_bulk (m : Measure Base) (f : Base → ℝ) :
    eLpNorm (fun z => f z ^ 2) 2 m = eLpNorm f 4 m ^ 2 := by
  have h := eLpNorm_enorm_rpow (p := 2) (μ := m) f (q := 2) two_pos
  rw [show (2:ℝ≥0∞) * ENNReal.ofReal 2 = 4 by
    rw [ENNReal.ofReal_ofNat]; norm_num,ENNReal.rpow_two] at h
  rw [← h]
  refine eLpNorm_congr_enorm_ae (.of_forall fun z => ?_)
  rw [enorm_eq_self,ENNReal.rpow_two,enorm_pow]

theorem square_mixed (S : ℝ) (f : Base → ℝ) :
    tx S 1 4 (fun z => f z ^ 2) = tx S 2 8 f ^ 2 := by
  have hi (t : ℝ) : eLpNorm (fun x => f (t,x) ^ 2) 4 volume =
      eLpNorm (fun x => f (t,x)) 8 volume ^ 2 := by
    have h := eLpNorm_enorm_rpow (p := 4) (μ := (volume : Measure X)) (fun x => f (t,x))
      (q := 2) two_pos
    rw [show (4:ℝ≥0∞) * ENNReal.ofReal 2 = 8 by
      rw [ENNReal.ofReal_ofNat]; norm_num,ENNReal.rpow_two] at h
    rw [← h]
    refine eLpNorm_congr_enorm_ae (.of_forall fun z => ?_)
    rw [enorm_eq_self,ENNReal.rpow_two,enorm_pow]
  have h := eLpNorm_enorm_rpow (p := 1) (μ := time S)
    (fun t => eLpNorm (fun x => f (t,x)) 8 volume) (q := 2) two_pos
  rw [show (1:ℝ≥0∞) * ENNReal.ofReal 2 = 2 by rw [one_mul,ENNReal.ofReal_ofNat],
    ENNReal.rpow_two] at h
  rw [tx,tx,← h]
  refine eLpNorm_congr_enorm_ae (.of_forall fun t => ?_)
  rw [hi,enorm_eq_self,enorm_eq_self,enorm_eq_self,ENNReal.rpow_two]

/-- Tonelli with `S ≤ 1`: the bulk quartic norm is at most the supremum of the section norms. -/
theorem bulk_sect (hf : ContinuousOn f (strip S)) : eLpNorm f 4 P.μ ≤ sect P f := by
  have he (y : ℝ) : ‖y‖ₑ ^ 4 = ENNReal.ofReal (|y| ^ 4) := by
    rw [← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_pow (abs_nonneg y)]
  refine (ENNReal.pow_le_pow_left_iff (n := 4) (by norm_num)).mp ?_
  simp only [RaySup.fourth_norm,he]
  rw [(P.slab_integral (f := fun z => |f z| ^ 4) (hf.abs.pow 4)).1]
  calc _ ≤ ∫⁻ _ in Icc 0 S, sect P f ^ 4 := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        simp only [← he]
        rw [← RaySup.fourth_norm (P.area t) fun x => f (t,x)]
        exact pow_le_pow_left' (le_add_self.trans (sect_ge P ht f)) 4
    _ = sect P f ^ 4 * ENNReal.ofReal S := by
        rw [setLIntegral_const,Real.volume_Icc,sub_zero]
    _ ≤ sect P f ^ 4 := mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr P.time.2)

end Curvature.Optical.FixedFace.Traces
