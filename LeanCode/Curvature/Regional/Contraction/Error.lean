import Curvature.Regional.Contraction.Fields

/-!
# The mixed-norm error term

Lemma `st:scalar-region:contraction`. Integrate over actual time
fibres, using the pointwise lapse bound and the L∞–L² inequality on
each fibre. This works directly in extended norms without restricting
the essential supremum in time or changing either cap.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Regional.Contraction
open Cartan (ReferenceSlab PhaseFamily Coefficients Potential)
open ScalarRegion (cutDerivative projection SmoothNear normalEntry)
open WeylArray (epsilon)
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

local notation "b₃" => (EuclideanSpace.basisFun (Fin 3) ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {K : Type*} {z : K → M → ℝ} {D : Set M}

def errorLength (C : Setting I g t) (B : Potential I M) (p : M) :=
  √(∑ i, ∑ u, ∑ v, B.error C i p u v ^ 2)

theorem error_continuous (C : Setting I g t) (B : Potential I M) :
    Continuous (errorLength C B) :=
  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun u _ =>
    continuous_finsetSum _ fun v _ => (B.smooth_error C i u v).mdifferentiable.continuous.pow 2).sqrt

def remainder (C : Setting I g t) (B : Potential I M) (z : K → M → ℝ)
    (u v : Slot) (p : M) :=
  pair (fun i => B.error C i p u v) (gradient C z p)

theorem remainder_continuous (C : Setting I g t) (B : Potential I M)
    (u v : Slot) (hz : SmoothNear I D z) : ContinuousOn (remainder C B z u v) D :=
  pair_continuous C hz fun i =>
    (B.smooth_error C i u v).mdifferentiable.continuous.continuousOn

variable [Fintype K]

theorem remainder_pointwise (C : Setting I g t) (B : Potential I M) (z : K → M → ℝ)
    (u v : Slot) (p : M) :
    ‖remainder C B z u v p‖ ≤ errorLength C B p * size (gradient C z p) := by
  refine (pair_bound _ _).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)) (Real.sqrt_nonneg _))
  exact (Finset.single_le_sum (f := fun b => B.error C i p u b ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, B.error C i p a b ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ u))

variable {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {h : ReferenceSlab C J a b Φ}
    {Γ : Type*} [MeasurableSpace Γ] {C₀ : ℝ} {ν : Measure Γ} {P : PhaseFamily h C₀ ν}

attribute [local instance] Cartan.ReferenceSlab.leafCountable

def mixedError (h : ReferenceSlab C J a b Φ) (B : Potential I M) :=
  eLpNorm (fun s => (Cartan.Mixed.Size.lp ⊤).eval (h.slab.slice b₃ s)
    (fun p => (errorLength C B p).toNNReal)) 2 (volume.restrict J.carrier)

theorem mixedError_eq (h : ReferenceSlab C J a b Φ) (B : Potential I M) :
    mixedError h B =
      eLpNorm (fun s => eLpNorm (errorLength C B) ⊤ (h.slab.slice b₃ s)) 2
        (volume.restrict J.carrier) := by
  simp only [mixedError,Cartan.Mixed.Size.eval,errorLength,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  rfl

theorem slice_spatial (h : ReferenceSlab C J a b Φ) (hD : MeasurableSet D)
    (hz : SmoothNear I D z) (s : J) :
    eLpNorm (D.indicator (fun p => size (gradient C z p))) 2 (h.slab.slice b₃ s.val) ≤
      spatialEnergy h D z := by
  have hm := measurable_mask hD (size_continuous C hz)
  rw [h.slab.slice_eq b₃ s,eLpNorm_map_measure hm.aestronglyMeasurable
    (h.slab.embedding s).continuous.measurable.aemeasurable]
  change eLpNorm ((Subtype.val ⁻¹' D).indicator
    (fun q : Leaf J t s => size (gradient C z q.val))) 2 (h.μ s) ≤ _
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hD.preimage measurable_subtype_coe)]
  exact le_iSup (fun a : J => eLpNorm (fun q : Leaf J t a => size (gradient C z q.val)) 2
    ((h.μ a).restrict (Subtype.val ⁻¹' D))) s

theorem slice_remainder (h : ReferenceSlab C J a b Φ) (B : Potential I M)
    (u v : Slot) (hD : MeasurableSet D) (hz : SmoothNear I D z) (s : J) :
    eLpNorm (D.indicator (remainder C B z u v)) 2 (h.slab.slice b₃ s.val) ≤
      eLpNorm (errorLength C B) ⊤ (h.slab.slice b₃ s.val) * spatialEnergy h D z := by
  let f := D.indicator (fun p => size (gradient C z p))
  have hm : Measurable f := measurable_mask hD (size_continuous C hz)
  refine le_trans (b := eLpNorm (fun p => errorLength C B p * f p) 2
    (h.slab.slice b₃ s.val)) (eLpNorm_mono fun p => ?_) ?_
  · by_cases hp : p ∈ D
    · rw [indicator_of_mem hp,Real.norm_eq_abs]
      exact (remainder_pointwise C B z u v p).trans
        (by rw [show f p = _ from indicator_of_mem hp _]; exact le_abs_self _)
    · rw [indicator_of_notMem hp,norm_zero]
      exact norm_nonneg _
  · exact (Background.scalar_holder (p := ⊤) (q := 2)
      (error_continuous C B).aestronglyMeasurable hm.aestronglyMeasurable).trans
      (mul_le_mul_right (slice_spatial h hD hz s) _)

variable [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)

theorem error_bound (h : ReferenceSlab C J a b Φ) (B : Potential I M)
    (u v : Slot) (hD : MeasurableSet D) (hz : SmoothNear I D z) :
    eLpNorm (remainder C B z u v) 2 ((h.spacetime e).restrict D) ≤
      mixedError h B * spatialEnergy h D z := by
  let L (s : ℝ) := eLpNorm (errorLength C B) ⊤ (h.slab.slice b₃ s)
  have hL : Measurable L := Cartan.Mixed.measurable_lp (h.slab.measurable_slice b₃)
    (error_continuous C B).measurable ⊤
  have he : mixedError h B ^ 2 = ∫⁻ s in J.carrier, L s ^ 2 := by
    rw [mixedError_eq,eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]
    simp only [L,enorm_eq_self,ENNReal.rpow_two]
  have hm := measurable_mask hD (remainder_continuous C B u v hz)
  apply le_of_square
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hD,two_square,mul_pow,he,
    ← lintegral_mul_const _ (hL.pow_const 2),Cartan.ReferenceSlab.spacetime,
    h.slab.coarea e b₃ (hm.enorm.pow_const 2)]
  refine setLIntegral_mono' J.connected.measurableSet fun s hs => ?_
  have hh := pow_le_pow_left₀ zero_le (slice_remainder h B u v hD hz ⟨s,hs⟩) 2
  rw [two_square,mul_pow] at hh
  refine le_trans (lintegral_mono fun p => ?_) hh
  exact mul_le_of_le_one_right' ((ENNReal.ofReal_le_ofReal (h.lapse_le p)).trans_eq ENNReal.ofReal_one)

end Curvature.Regional.Contraction
