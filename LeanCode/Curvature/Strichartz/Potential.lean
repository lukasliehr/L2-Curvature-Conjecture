import Curvature.Strichartz.Potential.Bounds

/-!
# Euclidean fractional integration on almost-everywhere classes

For step 3 of `sc:strichartz:HLS` use the common conull set for
the two input sections in the addition law. The resulting bounded
linear map agrees with the Bochner integral for every representative.
The absolute estimate retains the real version that is zero on the
divergence set.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strichartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f g : E → ℂ} {α p : ℝ}

local notation "d" => (finrank ℝ E : ℝ)
local notation "q" => target (finrank ℝ E) α p
local notation "P" => Lp ℂ (ENNReal.ofReal p) (volume : Measure E)
local notation "Q" => Lp ℂ (ENNReal.ofReal q) (volume : Measure E)

omit [Nontrivial E] in
theorem potential_add (mf : Measurable f) (mg : Measurable g)
    (hf : PotentialBound α p f) (hg : PotentialBound α p g) :
    potential α (f+g) =ᵐ[volume] potential α f + potential α g := by
  filter_upwards [hf.finite,hg.finite] with x hx hy
  have he : sectionValue α (f+g) x = sectionValue α f x + sectionValue α g x :=
    funext fun _ => mul_add _ _ _
  rw [Pi.add_apply,potential,potential,potential,he]
  exact integral_add ((integral_iff α mf x).mpr hx) ((integral_iff α mg x).mpr hy)

omit [Nontrivial E] in
theorem potential_smul (α : ℝ) (c : ℂ) (f : E → ℂ) :
    potential α (c • f) = c • potential α f := by
  funext x
  have he : sectionValue α (c • f) x = c • sectionValue α f x :=
    funext fun _ => mul_left_comm _ _ _
  rw [Pi.smul_apply,potential,potential,he]
  exact integral_smul c (sectionValue α f x)

/-- The class map with the output exponent determined by the dimension. -/
def rieszMap (ha : 0 < α) (hd : α < d) (hp : 1 < p) (h : p < d/α) : P →ₗ[ℂ] Q where
  toFun u := (hls_bound ha hd hp h (Lp.memLp u)).mem.toLp _
  map_add' u v := by
    apply Lp.ext
    apply (hls_bound ha hd hp h (Lp.memLp (u+v))).mem.coeFn_toLp.trans
    rw [potential_congr α (Lp.coeFn_add u v)]
    have hu := hls_bound ha hd hp h (Lp.memLp u)
    have hv := hls_bound ha hd hp h (Lp.memLp v)
    exact (potential_add (Lp.stronglyMeasurable u).measurable (Lp.stronglyMeasurable v).measurable
      hu hv).trans ((hu.mem.coeFn_toLp.symm.add hv.mem.coeFn_toLp.symm).trans
      (Lp.coeFn_add _ _).symm)
  map_smul' c u := by
    apply Lp.ext
    apply (hls_bound ha hd hp h (Lp.memLp (c • u))).mem.coeFn_toLp.trans
    rw [potential_congr α (Lp.coeFn_smul c u),potential_smul]
    exact (((hls_bound ha hd hp h (Lp.memLp u)).mem.coeFn_toLp.symm.const_smul c).trans
      (Lp.coeFn_smul c _).symm)

theorem rieszMap_ae (ha : 0 < α) (hd : α < d) (hp : 1 < p) (h : p < d/α)
    (u : P) (hu : ⇑u =ᵐ[volume] f) :
    ⇑(rieszMap ha hd hp h u) =ᵐ[volume] potential α f := by
  rw [← potential_congr α hu]
  exact (hls_bound ha hd hp h (Lp.memLp u)).mem.coeFn_toLp

theorem rieszMap_norm (ha : 0 < α) (hd : α < d) (hp : 1 < p) (h : p < d/α)
    (u : P) :
    ‖rieszMap ha hd hp h u‖ ≤ hlsCost E α p * ‖u‖ := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (exponents ha hp h).1.le⟩
  have hc := hlsCost_pos ha hp h
  have hu := hls_bound ha hd hp h (Lp.memLp u)
  have he := hu.dominated.trans hu.bound
  rw [← eLpNorm_congr_ae (rieszMap_ae ha hd hp h u EventuallyEq.rfl),
    ← Lp.enorm_def,← Lp.enorm_def,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hc.le] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (norm_nonneg _))).mp he

theorem hls (ha : 0 < α) (hd : α < d) (hp : 1 < p) (h : p < d/α) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨ENNReal.one_le_ofReal.mpr (exponents ha hp h).1.le⟩
    (∀ f : E → ℂ, MemLp f (ENNReal.ofReal p) volume → PotentialBound α p f) ∧
    ∃ T : P →L[ℂ] Q, ‖T‖ ≤ hlsCost E α p ∧
      ∀ (u : P) (f : E → ℂ), ⇑u =ᵐ[volume] f → ⇑(T u) =ᵐ[volume] potential α f := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (exponents ha hp h).1.le⟩
  let T := (rieszMap ha hd hp h).mkContinuous (hlsCost E α p) (rieszMap_norm ha hd hp h)
  exact ⟨fun _ => hls_bound ha hd hp h,T,
    T.opNorm_le_bound (hlsCost_pos ha hp h).le (rieszMap_norm ha hd hp h),
    fun u _ => rieszMap_ae ha hd hp h u⟩

end Curvature.Strichartz
