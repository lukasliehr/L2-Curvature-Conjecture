import Curvature.Strichartz.Parametrix.Annular.Components
import Curvature.Strichartz.Parametrix.Derivatives
import Curvature.Strichartz.Parametrix.Remainder.Hessian

/-!
# Annular estimates for both spatial derivatives

Theorem `ST:cor:strichl4`. For data on the annulus `μ/2 ≤ |ξ| ≤ 2μ` the arrays `∂Sg` and `∂²Sg`
are bounded in `L⁴(dV)`. In case (H) one has `μ = 2^j` with `j ≥ 0`, the dispersive hypothesis and
(E2) at `j`. In case (L) the quadratic operators have norm at most `C_{E2} μ^{-1}` on the annulus,
and the restriction `μ < 1` is not needed.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Real Manifold Topology
noncomputable section

universe w

namespace Curvature.Strichartz

open Angular (Sphere)
open Harmonic (X)
open Restart.Completed.Annular (phaseIntegral)
open Sobolev (Domain)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4

/-- The constant `C_S`. -/
def annularHigh (CD CE1 CE2 Cb C₄ : ℝ≥0) (κ : ℝ → ℝ) : ℝ :=
  max 1 (max (3 * highConstant CD CE1 Cb κ 1)
    (9 * (highConstant CD CE2 Cb κ 2 + remainderConstant Cb C₄)))

/-- The constant `C_L'`. -/
def annularLow (CE1 CE2 Cb C₄ : ℝ≥0) : ℝ :=
  max (max 1 (3 * lowConstant CE1 Cb 1)) (max (9 * (lowConstant CE2 Cb 2 + remainderConstant Cb C₄))
    (3 * ((sliceRate CE1 1)^(2/7:ℝ) * (pointRate Cb 1)^(5/7:ℝ))))

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)
    {τ : ℝ} {u : M × Sphere → ℝ}

namespace Inputs

/-- The spatial part of (E1). -/
def E1Spatial (u : M × Sphere → ℝ) (CE1 : ℝ≥0) : Prop := ∀ f, Annular f → ∀ (i : Fin 3) (s : J),
  leafNorm h 2 s (phaseIntegral u (fun x => (frameD h.setting u i.succ x : ℂ)) f) ≤
    CE1 * spectralNorm f

/-- The hypothesis (E2) at one frequency `2^j`. -/
def E2At (u : M × Sphere → ℝ) (j : ℕ) (CE2 : ℝ≥0) : Prop := ∀ (i k : Fin 3) (f : Domain 3 → ℂ),
  Annular f → (∀ᵐ ξ, ‖ξ‖ ∉ Icc ((2:ℝ) ^ ((j:ℤ)-2)) (2 ^ ((j:ℤ)+2)) → f ξ = 0) → ∀ s : J,
    leafNorm h 2 s (phaseIntegral u (fun x => (frameD h.setting u i.succ x : ℂ) *
      (frameD h.setting u k.succ x : ℂ)) f) ≤ CE2 * spectralNorm f

/-- The bound of case (L) for the quadratic operators on the annulus at `μ`. -/
def E2Low (u : M × Sphere → ℝ) (μ : ℝ) (CE2 : ℝ≥0) : Prop := ∀ (i k : Fin 3) (f : Domain 3 → ℂ),
  MemLp f 2 volume → (∀ᵐ ξ, ‖ξ‖ ∉ Icc (μ/2) (2*μ) → f ξ = 0) → ∀ s : J,
    leafNorm h 2 s (phaseIntegral u (fun x => (frameD h.setting u i.succ x : ℂ) *
      (frameD h.setting u k.succ x : ℂ)) f) ≤ ENNReal.ofReal (CE2 * μ⁻¹) * spectralNorm f

variable {h}

theorem E1.spatial {CE1 : ℝ≥0} (H : E1 h u CE1) : E1Spatial h u CE1 :=
  fun f hf i s => H f hf i.succ s

theorem E2.at {CE2 : ℝ≥0} (H : E2 h u CE2) (j : ℕ) : E2At h u j CE2 := fun i k => H i k j

end Inputs

section Entries

variable (U : Phase A₄ g t τ u) {f : Domain 3 → ℂ} (hf : Annular f)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
include U in
theorem Phase.frame_continuous (C : Connection.Setting A₄ g t) (α : Fin 4) :
    Continuous (frameD C u α) :=
  (Coarea.scalar_contMDiff (frameD_smooth C U.smooth α)).continuous

omit [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] in
include hf U in
/-- Every amplitude integral with datum `λ^m g` is continuous. -/
theorem Phase.power_continuous {A : M × Sphere → ℝ} (hA : Continuous A) (m : ℕ) :
    Continuous (phaseIntegral u (fun x => (A x : ℂ)) (radialPower m f)) :=
  phaseIntegral_continuous U.continuous (Complex.continuous_ofReal.comp hA)
    (moment_zero (m := 0) (radialPower_moment (m := 0) (k := m) (by
      rw [zero_add]
      exact hf.moment m)))

include h in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem Phase.first_le {Cb : ℝ≥0} (hA : Inputs.Amp U Cb) (i : Fin 3) (w : M × Sphere) :
    |frameD h.setting u i.succ w| ≤ (Cb:ℝ)^1 := by
  have hc : (0:ℝ) < Cb := one_pos.trans_le (NNReal.coe_le_coe.mpr hA.1)
  rw [pow_one]
  exact (U.frame_space_le h.setting h.slab.slab i w.1 w.2).trans
    (inv_le_of_inv_le₀ hc (hA.2 w.1 w.2).1)

include h in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem Phase.second_le {Cb : ℝ≥0} (hA : Inputs.Amp U Cb) (i k : Fin 3) (w : M × Sphere) :
    |frameD h.setting u i.succ w * frameD h.setting u k.succ w| ≤ (Cb:ℝ)^2 := by
  have h₁ := U.first_le h hA
  rw [abs_mul,pow_two]
  rw [pow_one] at h₁
  exact mul_le_mul (h₁ i w) (h₁ k w) (abs_nonneg _) Cb.coe_nonneg

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {e : Y → M} (he : Measurable e)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
include he hp hf U

/-- The norm of `∂Sg` from the norms of its components. -/
theorem Phase.spatial_bound (C : Connection.Setting A₄ g t) {c : ℝ≥0∞} (hc : ∀ i : Fin 3,
    eLpNorm (fun y => phaseIntegral u (fun x => (frameD C u i.succ x : ℂ)) (radialPower 1 f) (e y))
      p ν ≤ c) :
    AEStronglyMeasurable (fun y => spatialD C (wave u f) (e y)) ν ∧
      eLpNorm (fun y => spatialD C (wave u f) (e y)) p ν ≤ 3 * c := by
  have h₁ (i : Fin 3) (y : Y) : spatialD C (wave u f) (e y) i = Complex.I *
      phaseIntegral u (fun x => (frameD C u i.succ x : ℂ)) (radialPower 1 f) (e y) :=
    congrFun (partialD_wave C U.smooth (hf.moment 1) i.succ) (e y)
  have h₂ (i : Fin 3) : AEStronglyMeasurable (fun y => spatialD C (wave u f) (e y) i) ν := by
    simp only [h₁]
    exact ((continuous_const.mul (U.power_continuous hf (U.frame_continuous C i.succ)
      1)).measurable.comp he).aestronglyMeasurable
  refine ⟨array_measurable h₂,(array_bound h₂ hp (c := c) fun i => ?_).trans_eq (by
    rw [Fintype.card_fin,Nat.cast_ofNat])⟩
  refine Eq.trans_le (eLpNorm_congr_norm_ae (.of_forall fun y => ?_)) (hc i)
  rw [h₁,norm_mul,Complex.norm_I,one_mul]

/-- The norm of `∂²Sg` from the norms of the quadratic operators and of the Hessian remainder. -/
theorem Phase.second_bound (C : Connection.Setting A₄ g t) {c c' : ℝ≥0∞} (hc : ∀ i k : Fin 3,
    eLpNorm (fun y => phaseIntegral u
      (fun x => ((frameD C u i.succ x * frameD C u k.succ x : ℝ) : ℂ))
        (radialPower 2 f) (e y)) p ν ≤ c) (hc' : ∀ i k : Fin 3,
    eLpNorm (fun y => phaseIntegral u (fun x => (frameH C u i k x : ℂ)) (radialPower 1 f) (e y))
      p ν ≤ c') :
    AEStronglyMeasurable (fun y => secondD C (wave u f) (e y)) ν ∧
      eLpNorm (fun y => secondD C (wave u f) (e y)) p ν ≤ 9 * (c + c') := by
  have h₁ (i : Fin 3 × Fin 3) (y : Y) : secondD C (wave u f) (e y) i = Complex.I *
      phaseIntegral u (fun x => (frameH C u i.1 i.2 x : ℂ)) (radialPower 1 f) (e y) -
        phaseIntegral u (fun x => ((frameD C u i.1.succ x * frameD C u i.2.succ x : ℝ) : ℂ))
          (radialPower 2 f) (e y) :=
    secondD_wave C U.smooth (hf.moment 2) i.1 i.2 (e y)
  have hH (i : Fin 3 × Fin 3) : AEStronglyMeasurable (fun y => Complex.I *
      phaseIntegral u (fun x => (frameH C u i.1 i.2 x : ℂ)) (radialPower 1 f) (e y)) ν :=
    ((continuous_const.mul (U.power_continuous hf (U.hessian_continuous C i.1 i.2)
      1)).measurable.comp he).aestronglyMeasurable
  have hQ (i : Fin 3 × Fin 3) : AEStronglyMeasurable (fun y => phaseIntegral u
      (fun x => ((frameD C u i.1.succ x * frameD C u i.2.succ x : ℝ) : ℂ))
        (radialPower 2 f) (e y)) ν :=
    ((U.power_continuous hf ((U.frame_continuous C i.1.succ).mul
      (U.frame_continuous C i.2.succ)) 2).measurable.comp he).aestronglyMeasurable
  have h₂ (i : Fin 3 × Fin 3) :
      AEStronglyMeasurable (fun y => secondD C (wave u f) (e y) i) ν := by
    simp only [h₁]
    exact (hH i).sub (hQ i)
  refine ⟨array_measurable h₂,(array_bound h₂ hp (c := c + c') fun i => ?_).trans_eq ?_⟩
  · simp only [h₁]
    refine (eLpNorm_sub_le (hH i) (hQ i) hp).trans ?_
    rw [add_comm c]
    refine add_le_add (Eq.trans_le (eLpNorm_congr_norm_ae (.of_forall fun y => ?_))
      (hc' i.1 i.2)) (hc i.1 i.2)
    rw [norm_mul,Complex.norm_I,one_mul]
  · rw [Fintype.card_prod,Fintype.card_fin]
    norm_num

end Entries

section Main

variable (U : Phase A₄ g t τ u) {CD CE1 CE2 Cb C₄ : ℝ≥0} (hA : Inputs.Amp U Cb)
    (H₄ : Inputs.H4 h U C₄) (h₁ : Inputs.E1Spatial h u CE1) {f : Domain 3 → ℂ}
    (hf : MemLp f 2 volume)
include hA H₄ h₁ hf

/-- **Theorem** `ST:cor:strichl4`, case (H). -/
theorem annular_high {κ : ℝ → ℝ} (K : Auxiliary κ) (hD : Inputs.Disp t u CD) (j : ℕ)
    (h₂ : Inputs.E2At h u j CE2) (hs : ∀ᵐ ξ, ‖ξ‖ ∉ Icc ((2:ℝ)^j/2) (2*2^j) → f ξ = 0) :
    MemLp (spatialD h.setting (wave u f)) 4 h.slab.spaceVolume ∧
      MemLp (secondD h.setting (wave u f)) 4 h.slab.spaceVolume ∧
      spaceNorm h 4 (spatialD h.setting (wave u f)) ≤
        ENNReal.ofReal (annularHigh CD CE1 CE2 Cb C₄ κ * ((2:ℝ)^j)^(3/2:ℝ)) * spectralNorm f ∧
      spaceNorm h 4 (secondD h.setting (wave u f)) ≤
        ENNReal.ofReal (annularHigh CD CE1 CE2 Cb C₄ κ * ((2:ℝ)^j)^(5/2:ℝ)) * spectralNorm f := by
  have hμ : (0:ℝ) < 2^j := by positivity
  have hμ₁ : (1:ℝ) ≤ 2^j := one_le_pow₀ one_le_two
  have hann : Annular f := .congr ((radialPower_annular hμ hf hs 0).1)
    (.of_forall fun ξ => by rw [radialPower,pow_zero,one_mul])
  have hc : (0:ℝ) < Cb := one_pos.trans_le (NNReal.coe_le_coe.mpr hA.1)
  have e₁ (i : Fin 3) := high_component h (U.frame_continuous h.setting i.succ) (U.first_le h hA i)
    U K hD j (fun f hf _ s => h₁ f hf i s) hf hs
  have e₂ (i k : Fin 3) := high_component h
    (A := fun x => frameD h.setting u i.succ x * frameD h.setting u k.succ x) (CE := CE2)
    ((U.frame_continuous h.setting i.succ).mul (U.frame_continuous h.setting k.succ))
    (U.second_le h hA i k) U K hD j (fun f hf hs s => by
      simpa only [Complex.ofReal_mul] using h₂ i k f hf hs s) hf hs
  have e₃ (i k : Fin 3) := (U.hessian_fourth h (fun p θ => (hA.2 p θ).2) H₄ hμ hf hs i k).2
  have hN : spectralNorm f < ⊤ := hf.2
  have b₁ := U.spatial_bound hann measurable_id (ν := h.slab.spaceVolume) (p := 4) (by norm_num)
    h.setting e₁
  have b₂ := U.second_bound hann measurable_id (ν := h.slab.spaceVolume) (p := 4) (by norm_num)
    h.setting e₂ fun i k => (e₃ i k).1.trans (e₃ i k).2
  have hr₁ : 3 * highConstant CD CE1 Cb κ 1 ≤ annularHigh CD CE1 CE2 Cb C₄ κ :=
    le_max_of_le_right (le_max_left _ _)
  have hr₂ : 9 * (highConstant CD CE2 Cb κ 2 + remainderConstant Cb C₄) ≤
      annularHigh CD CE1 CE2 Cb C₄ κ := le_max_of_le_right (le_max_right _ _)
  have hC : 0 ≤ remainderConstant Cb C₄ := by unfold remainderConstant; positivity
  have hB : 0 ≤ highConstant CD CE2 Cb κ 2 := by
    have := Abstract.strichartzConstant_pos.le
    have : 0 ≤ radialSize (radialProfile κ 2) :=
      le_max_of_le_left (integral_nonneg fun r => abs_nonneg _)
    unfold highConstant
    positivity
  have f₁ : spaceNorm h 4 (spatialD h.setting (wave u f)) ≤
      ENNReal.ofReal (annularHigh CD CE1 CE2 Cb C₄ κ * ((2:ℝ)^j)^(3/2:ℝ)) * spectralNorm f := by
    refine b₁.2.trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [← mul_assoc,show ((1:ℕ):ℝ)+1/2 = 3/2 by norm_num]
    exact mul_le_mul_of_nonneg_right hr₁ (by positivity)
  have f₂ : spaceNorm h 4 (secondD h.setting (wave u f)) ≤
      ENNReal.ofReal (annularHigh CD CE1 CE2 Cb C₄ κ * ((2:ℝ)^j)^(5/2:ℝ)) * spectralNorm f := by
    refine b₂.2.trans ?_
    rw [← add_mul,← mul_assoc,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat 9,← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hpow : ((2:ℝ)^j)^(9/4:ℝ) ≤ ((2:ℝ)^j)^(5/2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hμ₁ (by norm_num)
    rw [show ((2:ℕ):ℝ)+1/2 = 5/2 by norm_num]
    calc 9 * (highConstant CD CE2 Cb κ 2 * ((2:ℝ)^j)^(5/2:ℝ) +
          remainderConstant Cb C₄ * ((2:ℝ)^j)^(9/4:ℝ)) ≤
        9 * (highConstant CD CE2 Cb κ 2 * ((2:ℝ)^j)^(5/2:ℝ) +
          remainderConstant Cb C₄ * ((2:ℝ)^j)^(5/2:ℝ)) := by gcongr
      _ = 9 * (highConstant CD CE2 Cb κ 2 + remainderConstant Cb C₄) * ((2:ℝ)^j)^(5/2:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr₂ (by positivity)
  exact ⟨⟨b₁.1,f₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN)⟩,
    ⟨b₂.1,f₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN)⟩,f₁,f₂⟩

/-- **Theorem** `ST:cor:strichl4`, case (L). -/
theorem annular_low {μ : ℝ} (hμ : 0 < μ) (h₂ : Inputs.E2Low h u μ CE2)
    (hs : ∀ᵐ ξ, ‖ξ‖ ∉ Icc (μ/2) (2*μ) → f ξ = 0) :
    MemLp (spatialD h.setting (wave u f)) 4 h.slab.spaceVolume ∧
      MemLp (secondD h.setting (wave u f)) 4 h.slab.spaceVolume ∧
      spaceNorm h 4 (spatialD h.setting (wave u f)) ≤
        ENNReal.ofReal (annularLow CE1 CE2 Cb C₄ * μ^(7/4:ℝ)) * spectralNorm f ∧
      spaceNorm h 4 (secondD h.setting (wave u f)) ≤
        ENNReal.ofReal (annularLow CE1 CE2 Cb C₄ * μ^(9/4:ℝ)) * spectralNorm f ∧
      mixedNorm h 2 7 (spatialD h.setting (wave u f)) ≤
        ENNReal.ofReal (annularLow CE1 CE2 Cb C₄ * μ^(29/14:ℝ)) * spectralNorm f := by
  have hP (m : ℕ) := radialPower_annular hμ hf hs m
  have hann : Annular f := .congr (hP 0).1
    (.of_forall fun ξ => by rw [radialPower,pow_zero,one_mul])
  have hsp (m : ℕ) : ∀ᵐ ξ, ‖ξ‖ ∉ Icc (μ/2) (2*μ) → radialPower m f ξ = 0 :=
    hs.mono fun ξ hξ hn => by rw [radialPower,hξ hn,mul_zero]
  have q₁ (i : Fin 3) (s : J) : leafNorm h 2 s (phaseIntegral u
      (fun x => (frameD h.setting u i.succ x : ℂ)) (radialPower 1 f)) ≤
        ENNReal.ofReal (sliceRate CE1 1 * μ) * spectralNorm f := by
    refine (h₁ _ (hP 1).1 i s).trans ((mul_le_mul_right (hP 1).2 _).trans_eq ?_)
    rw [← mul_assoc,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul CE1.coe_nonneg,sliceRate]
    congr 2
    ring
  have q₂ (i k : Fin 3) (s : J) : leafNorm h 2 s (phaseIntegral u
      (fun x => ((frameD h.setting u i.succ x * frameD h.setting u k.succ x : ℝ) : ℂ))
        (radialPower 2 f)) ≤ ENNReal.ofReal (sliceRate CE2 2 * μ) * spectralNorm f := by
    have := h₂ i k _ (hP 2).1.memLp (hsp 2) s
    simp only [Complex.ofReal_mul]
    refine this.trans ((mul_le_mul_right (hP 2).2 _).trans_eq ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),sliceRate]
    congr 2
    field_simp
  have hc₁ (i : Fin 3) := U.frame_continuous h.setting i.succ
  have hu := U.continuous
  have e₁ (i : Fin 3) := low_component h (hc₁ i) (U.first_le h hA i) hu hμ hf hs (q₁ i)
  have e₂ (i k : Fin 3) := low_component h
    (A := fun x => frameD h.setting u i.succ x * frameD h.setting u k.succ x)
    ((hc₁ i).mul (hc₁ k)) (U.second_le h hA i k) hu hμ hf hs (q₂ i k)
  have e₃ (i k : Fin 3) := (U.hessian_fourth h (fun p θ => (hA.2 p θ).2) H₄ hμ hf hs i k).2
  have e₇ (i : Fin 3) (s : J) := low_slices h (hc₁ i) (U.first_le h hA i) hu hμ hf hs s (q₁ i s)
    (r := 7) (by norm_num)
  have hN : spectralNorm f < ⊤ := hf.2
  have b₁ := U.spatial_bound hann measurable_id (ν := h.slab.spaceVolume) (p := 4) (by norm_num)
    h.setting e₁
  have b₂ := U.second_bound hann measurable_id (ν := h.slab.spaceVolume) (p := 4) (by norm_num)
    h.setting e₂ fun i k => (e₃ i k).1.trans (e₃ i k).2
  have hr₁ : 3 * lowConstant CE1 Cb 1 ≤ annularLow CE1 CE2 Cb C₄ :=
    le_max_of_le_left (le_max_right _ _)
  have hr₂ : 9 * (lowConstant CE2 Cb 2 + remainderConstant Cb C₄) ≤ annularLow CE1 CE2 Cb C₄ :=
    le_max_of_le_right (le_max_left _ _)
  have hr₃ : 3 * ((sliceRate CE1 1)^(2/7:ℝ) * (pointRate Cb 1)^(5/7:ℝ)) ≤
      annularLow CE1 CE2 Cb C₄ := le_max_of_le_right (le_max_right _ _)
  have hC : 0 ≤ remainderConstant Cb C₄ := by unfold remainderConstant; positivity
  have hB := lowConstant_nonneg CE2 Cb 2
  have f₁ : spaceNorm h 4 (spatialD h.setting (wave u f)) ≤
      ENNReal.ofReal (annularLow CE1 CE2 Cb C₄ * μ^(7/4:ℝ)) * spectralNorm f := by
    refine b₁.2.trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [← mul_assoc,show (((1:ℕ):ℝ)+5/2)/2 = 7/4 by norm_num]
    exact mul_le_mul_of_nonneg_right hr₁ (by positivity)
  have f₂ : spaceNorm h 4 (secondD h.setting (wave u f)) ≤
      ENNReal.ofReal (annularLow CE1 CE2 Cb C₄ * μ^(9/4:ℝ)) * spectralNorm f := by
    refine b₂.2.trans ?_
    rw [← add_mul,← mul_assoc,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat 9,← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [show (((2:ℕ):ℝ)+5/2)/2 = 9/4 by norm_num,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr₂ (by positivity)
  have f₃ (s : J) : leafNorm h 7 s (spatialD h.setting (wave u f)) ≤
      ENNReal.ofReal (annularLow CE1 CE2 Cb C₄ * μ^(29/14:ℝ)) * spectralNorm f := by
    have b₃ := U.spatial_bound hann (e := fun x : Leaf J t s => x.val) measurable_subtype_coe
      (ν := h.slab.volume s) (p := 7) (by norm_num) h.setting fun i => by
        have := e₇ i s
        rw [ENNReal.ofReal_ofNat] at this
        exact this
    refine b₃.2.trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [show (((1:ℕ):ℝ)+3/2)*((7-2)/7)+2/7 = 29/14 by norm_num,
      show ((7-2)/7:ℝ) = 5/7 by norm_num,← mul_assoc,mul_comm ((pointRate Cb 1)^(5/7:ℝ))]
    exact mul_le_mul_of_nonneg_right hr₃ (by positivity)
  have hcont : Continuous (spatialD h.setting (wave u f)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rw [partialD_wave h.setting U.smooth (hann.moment 1) i.succ]
    exact continuous_const.mul (U.power_continuous hann (hc₁ i) 1)
  exact ⟨⟨b₁.1,f₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN)⟩,
    ⟨b₂.1,f₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN)⟩,f₁,f₂,
    mixedNorm_le h hcont.measurable 2 f₃⟩

end Main
end Curvature.Strichartz
