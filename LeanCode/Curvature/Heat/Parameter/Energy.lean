import Curvature.Heat.Parameter.Geometry

/-!
# Compact list norms and the least squares functional

For an input list f and a trial list v use the energy of v-f in the
pivot plus the gradient energy of v. Adding the input norm square to
the usual variational functional leaves all minimizers unchanged and
gives continuity by two compactly supported scalar integrals.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Heat.Parameter

open Sharp.Frame (Leaf ListSpace)
open Sharp.Frame.Leaf (Test)
open Plane (X)

variable {c : ℝ} {b : ℝ≥0∞} (P : Leaf c b) {r : ℕ}

def pivotSq (f : Test r) : ℝ := (eLpNorm f 2 P.P.μ).toReal ^ 2

def energy (f v : Test r) : ℝ :=
  pivotSq P (v - f) + (eLpNorm (P.gradLength v) 2 P.P.μ).toReal ^ 2

private theorem norm_sq {E : Type*} [NormedAddCommGroup E]
    {u : X → E} (hu : MemLp u 2 P.P.μ) :
    (eLpNorm u 2 P.P.μ).toReal ^ 2 = ∫ x, P.P.ρ x * ‖u x‖ ^ 2 := by
  have he : (eLpNorm u 2 P.P.μ).toReal ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂P.P.μ := by
    rw [hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness), ENNReal.toReal_ofNat]
    simp_rw [Real.rpow_two]
    rw [ENNReal.toReal_ofReal (by positivity)]
    simpa only [Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := ∫ x, ‖u x‖ ^ 2 ∂P.P.μ) (n := 2) (by positivity) (by decide)
  rw [he,Plane.Comparable.μ,integral_withDensity_eq_integral_toReal_smul
    P.P.density_smooth.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.P.density_pos _).le,smul_eq_mul]

namespace Joint

variable {I : Type*} [TopologicalSpace I] {K : I → ℝ} {M : I → ℝ≥0∞}
variable {L : ∀ t, Leaf (K t) (M t)} (h : Joint L)
include h

theorem norm_continuous {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {u : I → X → E} (hu : Continuous (Function.uncurry u))
    {C : Set X} (hC : IsCompact C) (hz : ∀ t x, x ∉ C → u t x = 0) :
    Continuous (fun t => (eLpNorm (u t) 2 (L t).P.μ).toReal ^ 2) := by
  have hm (t : I) : MemLp (u t) 2 (L t).P.μ :=
    (show Continuous (u t) from hu.comp (.prodMk_right t)).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hC (hz t))
  simp_rw [fun t => norm_sq (L t) (hm t)]
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support hC
    (h.density.mul (hu.norm.pow 2)).continuousOn ?_)
  intro t x _ hx
  simp [hz t x hx]

theorem pivot_continuous (v : Test r) : Continuous (fun t => pivotSq (L t) v) :=
  h.norm_continuous (u := fun _ => v) (v.contDiff.continuous.comp continuous_snd)
    v.hasCompactSupport (fun _ _ => image_eq_zero_of_notMem_tsupport)

theorem energy_continuous (f v : Test r) : Continuous (fun t => energy (L t) f v) :=
  (h.pivot_continuous (v-f)).add
    (h.norm_continuous (u := fun t => (L t).gradLength v) (h.gradient v)
      v.hasCompactSupport (fun t _ => gradient_zero (L t)))

end Joint
end Curvature.Heat.Parameter
