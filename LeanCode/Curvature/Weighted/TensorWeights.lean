import Curvature.Weighted.TensorWeights.Norms
import Curvature.Weighted.TensorWeights.Lift
import Curvature.Weighted.TensorChange

/-!
# Weighted two-tensors in the image chart

For `st:fd204-1:tensor-weights` the pointwise tensor change controls
all five arrays on the source. Transfer each square separately, with
Hölder exponents six and three on every mixed product.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.TensorWeights
open Extension.Ball.Density (D₁ D₂)
open Harmonic.MetricChange (jac)
open Harmonic.ExteriorChart (first_smooth first_first)
open RicciCoordinates (Mat)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω V : Region} {p : ℝ≥0∞} {f : X → E}

private theorem weighted (hf : MemLp (weight • f) p (vol Ω)) :
    MemLp (fun x => weight x * ‖f x‖) p (vol Ω) := by
  have he : (fun x => weight x * ‖f x‖) = fun x => ‖(weight • f) x‖ := by
    funext x
    rw [Pi.smul_apply',norm_smul,Real.norm_of_nonneg (weight_pos x).le]
  rw [he]
  exact hf.norm

private theorem inv_weighted (hf : MemLp (fun x => (weight x)⁻¹ • f x) 2 (vol Ω)) :
    MemLp (fun x => (weight x)⁻¹ * ‖f x‖) 2 (vol Ω) := by
  simpa only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos _).le)] using hf.norm

private theorem second_smooth (hf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (D₂ f) Ω :=
  (first_smooth (first_smooth hf)).congr fun _ hx => (first_first hf hx).symm

private theorem holder {f h : X → ℝ} (hf : MemLp f 6 (vol Ω)) (hh : MemLp h 3 (vol Ω)) :
    MemLp (fun x => f x * h x) 2 (vol Ω) := by
  letI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  exact hh.smul hf

variable {G K U G' K' : X → Mat 3} {v : X → X} {J₀ W₀ : ℝ}

set_option maxHeartbeats 240000 in
theorem transfer (h : Change Ω V (id+v) J₀ W₀) (hv : ContDiffOn ℝ ∞ v Ω)
    (hb : ∀ x ∈ Ω, ‖jac v x‖ ≤ 1/4) (hG : ContDiffOn ℝ ∞ G Ω) (hK : ContDiffOn ℝ ∞ K Ω)
    (hG' : ContDiffOn ℝ ∞ G' V) (hK' : ContDiffOn ℝ ∞ K' V)
    (he : ∀ x ∈ Ω, G' ((id+v : X → X) x) = ((jac (id+v) x)⁻¹)ᵀ * G x * (jac (id+v) x)⁻¹)
    (he' : ∀ x ∈ Ω, K' ((id+v : X → X) x) = ((jac (id+v) x)⁻¹)ᵀ * K x * (jac (id+v) x)⁻¹)
    (hB : ∀ x ∈ Ω, ‖G x‖ ≤ 9/2) (hg : MemWeighted Ω 2 (-1/2) (G-1))
    (hk : MemWeighted Ω 1 (-3/2) K) (hg₃ : MemLp (D₁ G) 3 (vol Ω))
    (hk₃ : MemLp K 3 (vol Ω))
    (hu₀ : MemLp (fun x => (weight x)⁻¹ • jac v x) 2 (vol Ω))
    (hu₁ : MemLp (D₁ (jac v)) 2 (vol Ω)) (hu₂ : MemLp (weight • D₂ (jac v)) 2 (vol Ω))
    (hu₃ : MemLp (D₁ (jac v)) 3 (vol Ω)) (hu₆ : MemLp (weight • D₁ (jac v)) 6 (vol Ω)) :
    MemWeighted V 2 (-1/2) (G'-1) ∧ MemWeighted V 1 (-3/2) K' := by
  have hm : MapsTo (id+v) Ω V := image_subset_iff.mp h.image.le
  have pg := fun x hx => TensorChange.pointwise Ω.isOpen hv hG hG' V.isOpen hm hb he (x := x) hx
  have pk := fun x hx => TensorChange.pointwise Ω.isOpen hv hK hK' V.isOpen hm hb he' (x := x) hx
  obtain ⟨ha,hc,hd⟩ := (metric_iff hG).mp hg
  obtain ⟨hi,hj⟩ := (second_iff hK).mp hk
  have h₀ : MemLp (fun x => (weight x)⁻¹ • (G x - 1)) 2 (vol Ω) :=
    ⟨(((weight_smooth.continuous.inv₀ (fun x => (weight_pos x).ne')).continuousOn).smul
      (hG.continuousOn.sub continuousOn_const)).aestronglyMeasurable Ω.isOpen.measurableSet,ha⟩
  have h₁ : MemLp (D₁ G) 2 (vol Ω) :=
    ⟨(first_smooth hG).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet,hc⟩
  have h₂ : MemLp (weight • D₂ G) 2 (vol Ω) :=
    ⟨(weight_smooth.continuous.continuousOn.smul (second_smooth hG).continuousOn).aestronglyMeasurable
      Ω.isOpen.measurableSet,hd⟩
  have k₀ : MemLp K 2 (vol Ω) := ⟨hK.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet,hi⟩
  have k₁ : MemLp (weight • D₁ K) 2 (vol Ω) :=
    ⟨(weight_smooth.continuous.continuousOn.smul (first_smooth hK).continuousOn).aestronglyMeasurable
      Ω.isOpen.measurableSet,hj⟩
  rw [metric_iff hG',second_iff hK']
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · refine h.neg_one (f := fun x => G' x - 1) (((inv_weighted (f := fun x => G x - 1) h₀).add
      (inv_weighted (f := jac v) hu₀)).const_mul 200000) ?_
    intro x hx
    refine (mul_le_mul_of_nonneg_left (pg x hx).2.1 (inv_nonneg.mpr (weight_pos x).le)).trans ?_
    simp only [Pi.add_apply]
    exact le_of_eq (by ring)
  · refine h.zero (f := D₁ G') ((h₁.norm.add (hu₁.norm.mul_const (9/2))).const_mul 200000) ?_
    intro x hx
    exact (pg x hx).2.2.1.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)) _) (by norm_num))
  · have H := (weighted h₂).add (holder (weighted hu₆) hg₃.norm)
    have H' := ((weighted hu₂).add (holder (weighted hu₆) hu₃.norm)).mul_const (9/2)
    refine h.one (f := D₂ G') ((H.add H').const_mul 200000) ?_
    intro x hx
    refine (mul_le_mul_of_nonneg_left (pg x hx).2.2.2 (weight_pos x).le).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (hB x hx)
        (add_nonneg (norm_nonneg _) (sq_nonneg _))) _) (by norm_num)) (weight_pos x).le)
    simp only [Pi.add_apply]
    exact le_of_eq (by ring)
  · exact h.zero (k₀.norm.const_mul 200000) (fun x hx => (pk x hx).1)
  · refine h.one (f := D₁ K') (((weighted k₁).add (holder (weighted hu₆) hk₃.norm)).const_mul 200000) ?_
    intro x hx
    refine (mul_le_mul_of_nonneg_left (pk x hx).2.2.1 (weight_pos x).le).trans ?_
    simp only [Pi.add_apply]
    exact le_of_eq (by ring)

end Curvature.Weighted.TensorWeights
